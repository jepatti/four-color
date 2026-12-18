import GenFan
import GenFiles
import GenKempe
import GenRounds
/-! Commands that build the n−3 fan proof. The only input is `records/landing_<par>.txt` (the landing classes, relative
to the project root). `writeStubs` runs the class-round search (GenRounds) and writes `derived/fanclean_<par>.json`
(which class wins in which round, with which split); each stub command then rebuilds its step's automata, finds the
step's Kempe certificate with the solver (GenKempe), and elaborates the result. The contract-word automata VE/VO are
closed forms (GenFan.vallVE/vallVO). -/
namespace GenFan
open Lean Elab Command GenCore

/-- the round record (which class wins in which round, with which split): DERIVED during the build by the class-round
search (GenRounds) from the reducer classes and the landing classes in records/landing_<par>.txt -/
def cleanPath (par : Nat) : String := s!"derived/fanclean_{par}.json"
def landingPath (par : Nat) : String := s!"records/landing_{par}.txt"
def vallPath : String := ""   -- unused: VE/VO are computed (GenFan.loadVall)
def pfx (par : Nat) : String := if par == 0 then "FE" else "FO"

/-- the .in automata text of class step i (same as the search wrote) -/
def stepIn (c : Ctx) (i : Nat) : String :=
  let w := c.W[i]!
  let Vf := minimise (classNfa c.par w.keys)
  let fj := c.W.filter (·.level < w.level)
  let U := if fj.isEmpty then union #[forget c.G0] else
    let M := minimise (classNfa c.par (fj.flatMap (·.keys)))
    union (#[forget c.G0] ++ PM.map fun pm => forget (ren M pm))
  s!"{SKIP w.split}\n" ++ ser (traceNfa Vf) ++ ser (traceNfa U)

/-- the Kempe certificate of class step `i`, found by the solver (GenKempe) from the step's automata -/
def stepC (c : Ctx) (i : Nat) : IO String := do
  -- guard: a class step whose words are empty would "win" vacuously; refuse it here (the kernel's cover check
  -- would reject it later anyway, since an empty class covers no contract word)
  if (minimise (classNfa c.par c.W[i]!.keys)).accSet.isEmpty then
    throw (IO.userError s!"class step {i}: its class automaton accepts no word")
  let (v, cTxt) := GenKempe.solve (stepIn c i)
  unless v.startsWith "WIN" do throw (IO.userError s!"class step {i}: no certificate found ({v})")
  return cTxt

def loadStep (par i : Nat) : IO Out := do
  let c ← mkCtx par (cleanPath par)
  IO.ofExcept (compute (stepIn c i) (← stepC c i))

syntax (name := f3data) "fan3_step_data " num num : command
@[command_elab f3data] def elabF3Data : CommandElab := fun stx => do
  let t0 ← IO.monoMsNow
  let o ← loadStep stx[1].isNatLit?.get! stx[2].isNatLit?.get!
  liftCoreM (addAll o (← getCurrNamespace))
  let t1 ← IO.monoMsNow
  elabText (files o 0).treeBody
  logInfo m!"fan3_step_data: {o.C.size} summaries, {o.A.size} atoms; generate+add {t1-t0} ms, tree {(← IO.monoMsNow)-t1} ms"

syntax (name := f3part) "fan3_step_part " num num num : command
@[command_elab f3part] def elabF3Part : CommandElab := fun stx => do
  let o ← loadStep stx[1].isNatLit?.get! stx[2].isNatLit?.get!
  elabText (partJobs (files o 0) stx[3].isNatLit?.get!)

syntax (name := f3final) "fan3_step_final " num num : command
@[command_elab f3final] def elabF3Final : CommandElab := fun stx => do
  let o ← loadStep stx[1].isNatLit?.get! stx[2].isNatLit?.get!
  elabText (files o 0).finalBody

/-- the generated text of a non-step module (J, K, KF, covers, joins, G0Fan) -/
def moduleText (par : Nat) (name : String) : IO String := do
  if name == "G0Fan" then return g0Txt
  let c ← mkCtx par (cleanPath par)
  let fs ← parityFiles c vallPath
  match fs.find? (·.1 == name) with
  | some (_, t) => return t
  | none => throw (IO.userError s!"no generated module {name}")

def dropImports (t : String) : String :=
  "\n".intercalate ((t.splitOn "\n").filter (fun l => !l.startsWith "import ")) 

syntax (name := f3mod) "fan3_module " num str : command
@[command_elab f3mod] def elabF3Mod : CommandElab := fun stx => do
  let t ← moduleText stx[1].isNatLit?.get! stx[2].isStrLit?.get!
  elabText (dropImports t)

/-- write `t` to `f` unless it already holds exactly `t` (keeps mtimes, so an interrupted build resumes) -/
def writeIfChanged (f : String) (t : String) : IO Unit := do
  if (← System.FilePath.pathExists f) then
    if (← IO.FS.readFile f) == t then return
  IO.FS.writeFile f t

/-- run the class-round search for both parities and write derived/fanclean_<par>.json (fanclean.py's format) -/
def deriveLevels (root : String) : IO Unit := do
  IO.FS.createDirAll s!"{root}/derived"
  for par in [0, 1] do
    let land := ((← IO.FS.readFile s!"{root}/{landingPath par}").splitOn "\n").filter (· ≠ "") |>.toArray
    let keys := allKeys par ++ land.map k2n
    let (won, left) ← rounds par keys (fun m => IO.println s!"parity {par} {m}")
    unless left.isEmpty do throw (IO.userError s!"parity {par}: {left.size} classes never win, e.g. {left[0]!}")
    let won := won.qsort (fun a b => a.1 < b.1)
    let lev := ", ".intercalate (won.toList.map fun (k, r, _) => s!"\"{k}\": {r}")
    let rec_ := ", ".intercalate (won.toList.map fun (k, r, sp) => s!"\{\"rnd\": {r}, \"key\": \"{k}\", \"split\": {sp}}")
    writeIfChanged s!"{root}/{cleanPath par}" s!"\{\"level\": \{{lev}}, \"rec\": [{rec_}]}\n"

/-- write the small stub modules that call the commands above (run once before `lake build`) -/
def writeStubs (root : String) : IO Unit := do
  deriveLevels root
  let sym := s!"{root}/FourColorGeometry/Sym"
  let H := HDR
  for par in [0, 1] do
    let c ← mkCtx par (s!"{root}/" ++ cleanPath par)
    let X := pfx par
    for i in [0:c.W.size] do
      let ln := s!"{X}{i}"
      let o ← IO.ofExcept (compute (stepIn c i) (← stepC c i))
      let np := (files o 0).np
      let ns := s!"namespace FourColor.Sym.{ln}\nopen FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse\n"
      let e := s!"end FourColor.Sym.{ln}\n"
      IO.FS.createDirAll s!"{sym}/{ln}"
      writeIfChanged s!"{sym}/{ln}/Tree.lean" ("import FourColorGeometry.Sym.SparseChunk\nimport GenFan3\n" ++ H ++ ns ++ s!"fan3_step_data {par} {i}\n" ++ e)
      for k in [0:np] do
        writeIfChanged s!"{sym}/{ln}/P{k}.lean" (s!"import FourColorGeometry.Sym.{ln}.Tree\n" ++ H ++ ns ++ s!"fan3_step_part {par} {i} {k}\n" ++ e)
      writeIfChanged s!"{sym}/{ln}.lean" (String.join ((List.range np).map (s!"import FourColorGeometry.Sym.{ln}.P{·}\n")) ++ H ++ ns ++ s!"fan3_step_final {par} {i}\n" ++ e)
    let fs ← parityFiles c (s!"{root}/" ++ vallPath)
    for (m, t) in fs do
      let imps := String.join (((t.splitOn "\n").filter (·.startsWith "import ")).map (· ++ "\n"))
      writeIfChanged s!"{sym}/{m}.lean" (imps ++ "import GenFan3\n" ++ H ++ s!"fan3_module {par} \"{m}\"\n")
  let imps := String.join (((g0Txt.splitOn "\n").filter (·.startsWith "import ")).map (· ++ "\n"))
  writeIfChanged s!"{sym}/G0Fan.lean" (imps ++ "import GenFan3\n" ++ H ++ "fan3_module 0 \"G0Fan\"\n")

end GenFan

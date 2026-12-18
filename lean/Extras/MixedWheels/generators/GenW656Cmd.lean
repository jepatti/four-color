import GenW656
import GenFiles
import GenKempe
/-! Commands that build the Kempe side of the wheel 6 5 6 5^(2k) proof. No input files: the 8 classes are defined in
GenW656 (CLASSES); `wins` runs the class rounds (GenKempe) to find each class's level and split; each stub command
then rebuilds its step's automata, finds the step's Kempe certificate with the solver, and elaborates the result. -/
namespace GenW
open Lean Elab Command GenCore

def stepInW (G0 : NFA (List Nat)) (W : Array Win) (w : Win) : String :=
  let Vf := minimise (classNfa 0 w.keys)
  let fj := W.filter (·.level < w.level)
  let U := if fj.isEmpty then union #[forget G0] else
    let M := minimise (classNfa 0 (fj.flatMap (·.keys)))
    union (#[forget G0] ++ PM.map fun pm => forget (ren M pm))
  s!"{SKIP w.split}\n" ++ ser (traceNfa Vf) ++ ser (traceNfa U)

/-- class rounds: a class wins in round r (level r - 1) with the first split whose step is a WIN against G0 and the
classes won in earlier rounds -/
def winsE : Except String (Array Win) := Id.run do
  let mut won : Array Win := #[]
  let mut todo := (Array.range CLASSES.size)
  for rnd in [0:6] do
    if todo.isEmpty then break
    let mut next := #[]; let mut new := #[]
    for i in todo do
      let mut hit : Option Nat := none
      for sp in [0, 1, 2] do
        let w : Win := ⟨CLASSES[i]!.1, #[([i], [])], rnd, sp⟩
        if ((GenKempe.solve (stepInW G0W won w) (emit := false)).1).startsWith "WIN" then hit := some sp; break
      match hit with
      | some sp => new := new.push (⟨CLASSES[i]!.1, #[([i], [])], rnd, sp⟩ : Win)
      | none => next := next.push i
    if new.isEmpty then return .error s!"round {rnd}: no class wins; left {next.size}"
    won := won ++ new; todo := next
  if !todo.isEmpty then return .error "classes left after 6 rounds"
  return .ok won

def ctxW : IO Ctx := do return mkCtxW (← IO.ofExcept winsE)

def stepC (c : Ctx) (i : Nat) : IO String := do
  if (minimise (classNfa 0 c.W[i]!.keys)).accSet.isEmpty then
    throw (IO.userError s!"class step {i}: its class automaton accepts no word")
  let (v, cTxt) := GenKempe.solve (stepInW c.G0 c.W c.W[i]!)
  unless v.startsWith "WIN" do throw (IO.userError s!"class step {i}: no certificate found ({v})")
  return cTxt

def loadStep (i : Nat) : IO Out := do
  let c ← ctxW
  IO.ofExcept (compute (stepInW c.G0 c.W c.W[i]!) (← stepC c i))

syntax (name := wdata) "w656_step_data " num : command
@[command_elab wdata] def elabWData : CommandElab := fun stx => do
  let o ← loadStep stx[1].isNatLit?.get!
  liftCoreM (addAll o (← getCurrNamespace))
  elabText (files o 0).treeBody

syntax (name := wpart) "w656_step_part " num num : command
@[command_elab wpart] def elabWPart : CommandElab := fun stx => do
  let o ← loadStep stx[1].isNatLit?.get!
  elabText (partJobs (files o 0) stx[2].isNatLit?.get!)

syntax (name := wfinal) "w656_step_final " num : command
@[command_elab wfinal] def elabWFinal : CommandElab := fun stx => do
  let o ← loadStep stx[1].isNatLit?.get!
  elabText (files o 0).finalBody

def moduleText (name : String) : IO String := do
  if name == "G0W" then return g0Txt
  let c ← ctxW
  match (parityFiles c).find? (·.1 == name) with
  | some (_, t) => return t
  | none => throw (IO.userError s!"no generated module {name}")

def dropImports (t : String) : String :=
  "\n".intercalate ((t.splitOn "\n").filter (fun l => !l.startsWith "import "))

syntax (name := wmod) "w656_module " str : command
@[command_elab wmod] def elabWMod : CommandElab := fun stx => do
  elabText (dropImports (← moduleText stx[1].isStrLit?.get!))

def writeIfChanged (f : String) (t : String) : IO Unit := do
  if (← System.FilePath.pathExists f) then
    if (← IO.FS.readFile f) == t then return
  IO.FS.writeFile f t

/-- write the small stub modules that call the commands above (run once before `lake build`) -/
def writeStubs (root : String) : IO Unit := do
  let c ← ctxW
  for w in c.W do IO.println s!"class {w.key}: level {w.level}, split {w.split}"
  let sym := s!"{root}/FourColorGeometry/Sym"
  let H := HDR
  for i in [0:c.W.size] do
    let ln := s!"{c.X}{i}"
    let o ← IO.ofExcept (compute (stepInW c.G0 c.W c.W[i]!) (← stepC c i))
    let np := (files o 0).np
    let ns := s!"namespace FourColor.Sym.{ln}\nopen FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse\n"
    let e := s!"end FourColor.Sym.{ln}\n"
    IO.FS.createDirAll s!"{sym}/{ln}"
    writeIfChanged s!"{sym}/{ln}/Tree.lean" ("import FourColorGeometry.Sym.SparseChunk\nimport GenW656Cmd\n" ++ H ++ ns ++ s!"w656_step_data {i}\n" ++ e)
    for k in [0:np] do
      writeIfChanged s!"{sym}/{ln}/P{k}.lean" (s!"import FourColorGeometry.Sym.{ln}.Tree\n" ++ H ++ ns ++ s!"w656_step_part {i} {k}\n" ++ e)
    writeIfChanged s!"{sym}/{ln}.lean" (String.join ((List.range np).map (s!"import FourColorGeometry.Sym.{ln}.P{·}\n")) ++ H ++ ns ++ s!"w656_step_final {i}\n" ++ e)
  for (m, t) in parityFiles c do
    let imps := String.join (((t.splitOn "\n").filter (·.startsWith "import ")).map (· ++ "\n"))
    writeIfChanged s!"{sym}/{m}.lean" (imps ++ "import GenW656Cmd\n" ++ H ++ s!"w656_module \"{m}\"\n")
  let imps := String.join (((g0Txt.splitOn "\n").filter (·.startsWith "import ")).map (· ++ "\n"))
  writeIfChanged s!"{sym}/G0W.lean" (imps ++ "import GenW656Cmd\n" ++ H ++ "w656_module \"G0W\"\n")

end GenW

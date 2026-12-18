import GenA9
import OddCls
/-! The odd-hub game (wheel `5 6^m`, `m` even ≥ 4), generated in Lean with no input files.

For each class `i` (see `OddCls`): `W` = the trace automaton of the class's color automaton (untrimmed, for the
completeness labels), `G` = the trace automaton of `U ∪` the six color permutations of each landing class
(keys `< OFF`: `U`; keys `≥ OFF`: copies `OddCls.ckey p j q`). The tagged solver finds the certificate of one
Kempe step from `W` into `G` with the class's pairing. Commands: `odd_live` (the live lists of the landing
classes), `odd_step_data/part/final i`, `odd_expect_lose`, `odd_info`; `writeStubsOdd` writes the stub modules. -/
namespace GenOdd
open Lean Elab Command GenCore GenT OddCls

/-- live keys of a landing class: the keys of its trimmed raw automaton -/
def liveList (i : Nat) : List Nat :=
  if isContract i then [] else ((buildTA #[0] (fun k c t => (rawStep i k c t).toArray) (· == 1) true).keys.qsort (· < ·)).toList

def liveArr : Array (List Nat) := (Array.range NCLS).map liveList
def liveF (i : Nat) : List Nat := liveArr.getD i []

/-- class `i`'s automaton with colors renamed by permutation `p` (accepts `p ∘ z` for the class words `z`) -/
def clsTAp (i p : Nat) : TA := buildTA #[0] (fun k c t => (cstepN liveF i k (permN (invP p) c) t).toArray) (· == 1) false
/-- renamed so that the class's skip letter is `c1`: the step then uses split 0 -/
def clsTA (i : Nat) : TA := clsTAp i (rho i)

def gstepN (i k c : Nat) (t : Bool) : Array Nat := Id.run do
  let mut out : Array Nat := if k < OFF then GenA9.ustep k c t else #[]
  if k == 0 then
    for j in land i do
      for p in [0:6] do
        for q in cstepN liveF j 0 (permN (invP p) c) t do out := out.push (ckey p j q)
  else if OFF ≤ k then
    let m := k - OFF; let p := m % 6; let j := m / 6 % 16
    for q in cstepN liveF j (m / 96) (permN (invP p) c) t do out := out.push (ckey p j q)
  return out

def gaccN (k : Nat) : Bool := if k < OFF then GenA9.uacc k else (k - OFF) / 96 == 1

def GTA (i : Nat) : TA := buildTA #[0] (gstepN i) gaccN true

def stepInG (i sp : Nat) (G : TA) : String := GenT.stepIn (sp + 1) (traceT (clsTAp i 0)) (traceT G)
def stepIn (i : Nat) : String := GenT.stepIn 1 (traceT (clsTA i)) (traceT (GTA i))

def loadStep (i : Nat) : IO GenT.Out := do
  let inp := stepIn i
  let (v, cTxt) := GenKempeT.solve inp
  unless v.startsWith "WIN" do throw (IO.userError s!"odd class {i}: no certificate ({v})")
  IO.ofExcept (GenT.compute inp cTxt)

/-! ### Labels -/
def colS (c : Nat) : String := #["c0", "c1", "c2", "c3"][c]!

def labText (i : Nat) : String :=
  let G := traceT (GTA i); let Wt := traceT (clsTA i)
  let gl := ", ".intercalate (G.lab.toList.map fun (k, c) => s!"({k}, {colS c})")
  let wl := ", ".intercalate (Wt.lab.toList.map fun (k, c) => s!"({k}, {colS c})")
  let idx := ", ".intercalate (((List.range Wt.n).filter (· != Wt.fin)).map toString)
  s!"def GLab : List (ℕ × Color) := [{gl}]\ndef WLab : List (ℕ × Color) := [{wl}]\ndef Widx : List ℕ := [{idx}]\n" ++
  s!"def Gfin : ℕ := {G.fin}\ndef Wfin : ℕ := {Wt.fin}\n"

/-! ### Commands -/
syntax (name := oddlive) "odd_live" : command
@[command_elab oddlive] def elabLive : CommandElab := fun _ => do
  let arms := String.join ((List.range NCLS).filterMap fun i =>
    if isContract i then none else some s!"  | {i} => {(liveF i)}\n")
  elabText s!"def liveL : Nat → List Nat\n{arms}  | _ => []\n"

syntax (name := odddata) "odd_step_data " num : command
@[command_elab odddata] def elabData : CommandElab := fun stx => do
  let o ← loadStep stx[1].isNatLit?.get!
  liftCoreM (GenT.addAll o (← getCurrNamespace))
  elabText (GenT.files o 0).treeBody

syntax (name := oddpart) "odd_step_part " num num : command
@[command_elab oddpart] def elabPart : CommandElab := fun stx => do
  let o ← loadStep stx[1].isNatLit?.get!
  elabText (GenT.partJobs (GenT.files o 0) stx[2].isNatLit?.get!)

syntax (name := oddfinal) "odd_step_final " num : command
@[command_elab oddfinal] def elabFinal : CommandElab := fun stx => do
  let i := stx[1].isNatLit?.get!
  let o ← loadStep i
  elabText ((GenT.files o 0).finalBody ++ labText i)

/-- negative control: class `i` with split `sp` and landing classes `ld` must have NO certificate -/
syntax (name := oddlose) "odd_expect_lose " num num "[" num,* "]" : command
@[command_elab oddlose] def elabLose : CommandElab := fun stx => do
  let i := stx[1].isNatLit?.get!; let sp := stx[2].isNatLit?.get!
  let ld := (stx[4].getSepArgs.map (·.isNatLit?.get!)).toList
  let G := buildTA #[0] (fun k c t => Id.run do
      let mut out : Array Nat := if k < OFF then GenA9.ustep k c t else #[]
      if k == 0 then
        for j in ld do
          for p in [0:6] do
            for q in cstepN liveF j 0 (permN (invP p) c) t do out := out.push (ckey p j q)
      else if OFF ≤ k then
        let m := k - OFF; let p := m % 6; let j := m / 6 % 16
        for q in cstepN liveF j (m / 96) (permN (invP p) c) t do out := out.push (ckey p j q)
      return out) gaccN true
  let (v, _) := GenKempeT.solve (stepInG i sp G) (emit := false)
  unless v.startsWith "LOSE" do throwError s!"control: expected LOSE, got {v}"
  logInfo m!"control (class {i}, split {sp}, lands {ld}): {v}"

syntax (name := oddinfo) "odd_info" : command
@[command_elab oddinfo] def elabInfo : CommandElab := fun _ => do
  for i in [0:NCLS] do
    let t0 ← IO.monoMsNow
    let (v, _) := GenKempeT.solve (stepIn i) (emit := false)
    logInfo m!"class {i} (round {round i}, skip {skip i + 1}, lands {land i}): W {(clsTA i).n} G {(GTA i).n} color states: {v} ({(← IO.monoMsNow) - t0} ms)"

def writeIfChanged (f : String) (t : String) : IO Unit := do
  if (← System.FilePath.pathExists f) then
    if (← IO.FS.readFile f) == t then return
  IO.FS.writeFile f t

/-- write the stub modules `FourColorGeometry/SymT/OddC/{Live, C<i>/{Tree,P*}, C<i>}.lean` -/
def writeStubsOdd (root : String) : IO Unit := do
  let dir := s!"{root}/FourColorGeometry/SymT/OddC"
  let H := "set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option Elab.async false\nset_option linter.all false\n"
  IO.FS.createDirAll dir
  writeIfChanged s!"{dir}/Live.lean" ("import GenOdd\n" ++ H ++ "namespace FourColor.SymT.OddC\nodd_live\nend FourColor.SymT.OddC\n")
  for i in [0:NCLS] do
    let o ← loadStep i
    let np := (GenT.files o 0).np
    let ns := s!"namespace FourColor.SymT.OddC.C{i}\nopen FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse FourColor.SymT\n"
    let e := s!"end FourColor.SymT.OddC.C{i}\n"
    IO.FS.createDirAll s!"{dir}/C{i}"
    writeIfChanged s!"{dir}/C{i}/Tree.lean" ("import FourColorGeometry.SymT.SparseT\nimport FourColorGeometry.Sym.SparseChunk\nimport GenOdd\n" ++ H ++ ns ++ s!"odd_step_data {i}\n" ++ e)
    for k in [0:np] do
      writeIfChanged s!"{dir}/C{i}/P{k}.lean" (s!"import FourColorGeometry.SymT.OddC.C{i}.Tree\n" ++ H ++ ns ++ s!"odd_step_part {i} {k}\n" ++ e)
    writeIfChanged s!"{dir}/C{i}.lean" (String.join ((List.range np).map (s!"import FourColorGeometry.SymT.OddC.C{i}.P{·}\n")) ++ H ++ ns ++ s!"odd_step_final {i}\n" ++ e)
    writeIfChanged s!"{dir}/L{i}.lean" (s!"import FourColorGeometry.SymT.OddC.C{i}\nimport FourColorGeometry.SymT.OddStep\n" ++ H ++
      s!"namespace FourColor.SymT.OddC.C{i}\nopen FourColor Color FourColor.SymT FourColor.SymT.Odd\n" ++
      "def glab (k : ℕ) : ℕ × Color := GLab.getD k (0, c0)\ndef wlab (k : ℕ) : ℕ × Color := WLab.getD k (0, c0)\n" ++
      s!"theorem gLabOK : LabOK 0 (fun s c t s' => gstepB {i} s c t s' = true) (fun s => gaccB s = true) G Gs Gfin glab :=\n" ++
      s!"  labOK_of 0 (gstepB {i}) gaccB (by decide +kernel)\n" ++
      s!"theorem wLabCompl : LabCompl 0 (cstepR {i}) (fun k => k == 1) W Ws Wfin Widx wlab :=\n" ++
      s!"  labCompl_of 0 (cstepR {i}) (fun k => k == 1) (by decide +kernel)\n" ++
      "theorem G_c0 : ∀ t, G c0 t = .nil := by intro t; cases t <;> rfl\n" ++
      s!"noncomputable def cert : ClsCert {i} := ⟨W, G, Ws, Wfin, Gs, Gfin, Widx, wlab, glab, step, gLabOK, wLabCompl, G_c0⟩\n" ++
      s!"end FourColor.SymT.OddC.C{i}\n")

end GenOdd

import GenT
/-! The tagged Kempe step for Winn's lone-pentagon wheels (A9), generated in Lean with no input files.

Ring positions in frame order: `B pC B (x B)^m pA a` with `B = 0`, `a = 1`; tags mark hexagon private vertices.
* `W` (contract words): accepts these colorings whose `x` region holds an odd (`par = 1`) number of tags;
* `U` (universal 5/6 wheel automaton): accepts a tagged ring coloring iff it extends to the wheel whose faces
  the tags spell (proved in `SymT.WheelExt`).
The step uses skip letter 1 (split 0). The commands below rebuild the automata, run the tagged solver, and
elaborate the certificate, the automata labels and the kernel checks; `writeStubsA9` writes the small modules
that call them. -/
namespace GenA9
open Lean Elab Command GenCore GenT

/-! ### `U` on `Nat` keys: `0` = start, `1 + h + 4 f0 + 16 k0 + 64 f + 256 np` -/
def uenc (h f0 k0 f np : Nat) : Nat := 1 + h + 4 * f0 + 16 * k0 + 64 * f + 256 * np
def udec (k : Nat) : Nat × Nat × Nat × Nat × Nat :=
  let m := k - 1; (m % 4, m / 4 % 4, m / 16 % 4, m / 64 % 4, m / 256)

def ustep (k c : Nat) (t : Bool) : Array Nat := Id.run do
  if k == 0 then
    if t then return #[]
    let mut out := #[]
    for h in [0:4] do
      for f in [0:4] do
        if f != h && f != c then out := out.push (uenc h f c f 0)
    return out
  let (h, f0, k0, f, np) := udec k
  if f == c then return #[]
  if t then return if np == 0 then #[uenc h f0 k0 f 1] else #[]
  return ((Array.range 4).filter fun g => g != h && g != f && g != c).map fun g => uenc h f0 k0 g 0

def uacc (k : Nat) : Bool := k != 0 && (let (_, f0, k0, f, _) := udec k; f != k0 && f != f0)

def UA : TA := buildTA #[0] ustep uacc true

/-! ### `W` on `Nat` keys: `0 1 2`, `x b = 3 + b`, `c b = 5 + b`, `a b = 7 + b`, `end b = 9 + b` -/
def wstep (k c : Nat) (t : Bool) : Array Nat :=
  let tb := if t then 1 else 0
  if k == 0 then (if c == 0 && !t then #[1] else #[])
  else if k == 1 then (if c != 0 && t then #[2] else #[])
  else if k == 2 then (if c == 0 && !t then #[3] else #[])
  else if k == 3 || k == 4 then
    let b := k - 3
    if c == 0 then #[] else #[5 + (b ^^^ tb), 7 + (b ^^^ (1 - tb))]
  else if k == 5 || k == 6 then (if c == 0 && !t then #[3 + (k - 5)] else #[])
  else if k == 7 || k == 8 then (if c == 1 && !t then #[9 + (k - 7)] else #[])
  else #[]

def wacc (par k : Nat) : Bool := k == 9 + par

/-- `W` is NOT trimmed: the completeness check (`LabCompl`) needs every successor -/
def WA (par : Nat) : TA := buildTA #[0] wstep (wacc par) false

def stepIn (par sp : Nat) : String := GenT.stepIn (sp + 1) (traceT (WA par)) (traceT UA)

def solveStep (par sp : Nat) : IO String := do
  let (v, cTxt) := GenKempeT.solve (stepIn par sp)
  unless v.startsWith "WIN" do throw (IO.userError s!"A9 step (parity {par}, split {sp}): no certificate ({v})")
  return cTxt

def loadStep (par : Nat) : IO GenT.Out := do
  IO.ofExcept (GenT.compute (stepIn par 0) (← solveStep par 0))

/-! ### Labels -/
def colS (c : Nat) : String := #["c0", "c1", "c2", "c3"][c]!
def bS (b : Nat) : String := if b == 1 then "true" else "false"
def uLab (k : Nat) : String :=
  if k == 0 then "none" else
    let (h, f0, k0, f, np) := udec k
    s!"some ⟨{colS h}, {colS f0}, {colS k0}, {colS f}, {bS np}⟩"
def wLab (k : Nat) : String :=
  if k == 0 then "WS.s0" else if k == 1 then "WS.s1" else if k == 2 then "WS.s2"
  else if k ≤ 4 then s!"WS.x {bS (k - 3)}" else if k ≤ 6 then s!"WS.c {bS (k - 5)}"
  else if k ≤ 8 then s!"WS.a {bS (k - 7)}" else s!"WS.e {bS (k - 9)}"

def labText (par : Nat) : String :=
  let G := traceT UA; let Wt := traceT (WA par)
  let gl := ", ".intercalate (G.lab.toList.map fun (k, c) => s!"({uLab k}, {colS c})")
  let wl := ", ".intercalate (Wt.lab.toList.map fun (k, c) => s!"({wLab k}, {colS c})")
  let idx := ", ".intercalate (((List.range Wt.n).filter (· != Wt.fin)).map toString)
  s!"def GLab : List (Option US × Color) := [{gl}]\ndef WLab : List (WS × Color) := [{wl}]\ndef Widx : List ℕ := [{idx}]\n"

/-! ### Commands -/
syntax (name := a9data) "a9_step_data " num : command
@[command_elab a9data] def elabData : CommandElab := fun stx => do
  let o ← loadStep stx[1].isNatLit?.get!
  liftCoreM (GenT.addAll o (← getCurrNamespace))
  elabText (GenT.files o 0).treeBody

syntax (name := a9part) "a9_step_part " num num : command
@[command_elab a9part] def elabPart : CommandElab := fun stx => do
  let o ← loadStep stx[1].isNatLit?.get!
  elabText (GenT.partJobs (GenT.files o 0) stx[2].isNatLit?.get!)

syntax (name := a9final) "a9_step_final " num : command
@[command_elab a9final] def elabFinal : CommandElab := fun stx => do
  let par := stx[1].isNatLit?.get!
  let o ← loadStep par
  elabText ((GenT.files o 0).finalBody ++ labText par)

/-- a step that must have NO certificate (negative control): fails unless the solver says LOSE -/
syntax (name := a9lose) "a9_expect_lose " num num : command
@[command_elab a9lose] def elabLose : CommandElab := fun stx => do
  let par := stx[1].isNatLit?.get!; let sp := stx[2].isNatLit?.get!
  let (v, _) := GenKempeT.solve (stepIn par sp) (emit := false)
  unless v.startsWith "LOSE" do throwError s!"control: expected LOSE, got {v}"
  logInfo m!"control (parity {par}, split {sp}): {v}"

syntax (name := a9info) "a9_info" : command
@[command_elab a9info] def elabInfo : CommandElab := fun _ => do
  let G := traceT UA; let Wt := traceT (WA 1)
  logInfo m!"U: {UA.n} color states, trace {G.n}; W: {(WA 1).n} color states, trace {Wt.n}"
  for par in [1, 0] do
    for sp in [0, 1, 2] do
      let t0 ← IO.monoMsNow
      let (v, _) := GenKempeT.solve (stepIn par sp) (emit := false)
      logInfo m!"parity {par} split {sp}: {v} ({(← IO.monoMsNow) - t0} ms)"

def writeIfChanged (f : String) (t : String) : IO Unit := do
  if (← System.FilePath.pathExists f) then
    if (← IO.FS.readFile f) == t then return
  IO.FS.writeFile f t

/-- write the stub modules `FourColorGeometry/SymT/A9C/{Tree,P*}.lean` and `A9C.lean` -/
def writeStubsA9 (root : String) : IO Unit := do
  let o ← loadStep 1
  let np := (GenT.files o 0).np
  let dir := s!"{root}/FourColorGeometry/SymT"
  let H := "set_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option Elab.async false\nset_option linter.all false\n"
  let ns := "namespace FourColor.SymT.A9C\nopen FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse FourColor.SymT\n"
  let e := "end FourColor.SymT.A9C\n"
  IO.FS.createDirAll s!"{dir}/A9C"
  writeIfChanged s!"{dir}/A9C/Tree.lean" ("import FourColorGeometry.SymT.A9Auto\nimport FourColorGeometry.Sym.SparseChunk\nimport GenA9\n" ++ H ++ ns ++ "a9_step_data 1\n" ++ e)
  for k in [0:np] do
    writeIfChanged s!"{dir}/A9C/P{k}.lean" ("import FourColorGeometry.SymT.A9C.Tree\n" ++ H ++ ns ++ s!"a9_step_part 1 {k}\n" ++ e)
  writeIfChanged s!"{dir}/A9C.lean" (String.join ((List.range np).map (s!"import FourColorGeometry.SymT.A9C.P{·}\n")) ++ H ++ ns ++ "a9_step_final 1\n" ++ e)

end GenA9

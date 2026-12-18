import GenFiles
import GenKempe
import GenNfa
/-! Franklin's wheel: the Kempe certificate `Sym/FrK` is rebuilt while Lean elaborates the stub modules
`Sym/FrK/Tree`, `Sym/FrK/P0`, `Sym/FrK/P1` and `Sym/FrK`, and the data module `Franklin/FrSymData` likewise. There
is no input file: the two word automata are defined below, the solver (GenKempe) finds the certificate from their
trace automata, and the kernel checks everything. Nothing here is trusted. -/
namespace GenFr
open Lean Elab Command GenCore

/-! ### The two word automata (Lean frame order `s t s (x r)^m x`) -/

/-- extension automaton: ring words that extend into hub and wheel. States `[tag, …]`, tags S A B X R L ACC = 0..6 -/
def g0step (s : List Nat) (c : Nat) : Array (List Nat) := Id.run do
  let C := [0, 1, 2, 3]; let mut out := #[]
  match s with
  | [0] => for h in C do for fb in C do for z in C do
      if h != fb && h != z && fb != z && c != fb && c != z then out := out.push [1, h, fb, z]
  | [1, h, fb, z] =>
      if c != fb then for fa in C do
        if fa != h && fa != fb && c != fa then out := out.push [2, h, z, fa]
  | [2, h, z, fa] =>
      if c != fa then for x in C do
        if x != h && x != fa && c != x then out := out.push [3, h, z, x]
  | [3, h, z, x] => if c != x then out := out.push [4, h, z, x]
  | [4, h, z, x] =>
      if c != x then
        for y in C do
          if y != h && y != x && c != y then out := out.push [3, h, z, y]
        if z != x && c != z then out := out.push [5, z]
  | [5, z] => if c != z then out := out.push [6]
  | _ => pure ()
  return out

def G0 : GenFan.NFA (List Nat) := GenFan.NFA.build #[[0]] g0step (· == [6])

def g0name (s : List Nat) : String :=
  let tag := ["S", "A", "B", "X", "R", "L", "ACC"].getD (s.headD 0) "?"
  match s.tail with
  | [] => s!"('{tag}',)"
  | t => s!"('{tag}', " ++ ", ".intercalate (t.map toString) ++ ")"

/-- contract words `c0 c2 c0 (x c0)^m x`, `m ≥ 2`, `x ≠ c0`. States 0, 1, 2, `[3, cnt]` (X), `[4, cnt]` (R), `[5]` (ACC) -/
def vstep (s : List Nat) (c : Nat) : Array (List Nat) :=
  match s with
  | [0] => if c == 0 then #[[1]] else #[]
  | [1] => if c == 2 then #[[2]] else #[]
  | [2] => if c == 0 then #[[3, 0]] else #[]
  | [4, cnt] => if c == 0 then #[[3, min (cnt + 1) 2]] else #[]
  | [3, cnt] => if c == 0 then #[] else if cnt ≥ 2 then #[[4, cnt], [5]] else #[[4, cnt]]
  | _ => #[]

def Vall : GenFan.NFA (List Nat) := GenFan.NFA.build #[[0]] vstep (· == [5])

def SKIP : Nat := 1

/-- the input of the Kempe solver: skip letter and the two trace automata -/
def inText : String := s!"{SKIP}\n" ++ GenFan.ser (GenFan.traceNfa Vall) ++ GenFan.ser (GenFan.traceNfa G0)

/-- the certificate text found by the solver -/
def certText : IO (String × String) := do
  let inTxt := inText
  let (v, cTxt) := GenKempe.solve inTxt
  unless v.startsWith "WIN" do throw (IO.userError s!"Franklin Kempe step: no certificate found ({v})")
  return (inTxt, cTxt)

/-! ### The data module `Franklin/FrSymData` -/
def COL (c : Nat) : String := s!"c{c}"
def pyList (l : Array Nat) : String := "[" ++ ", ".intercalate (l.toList.map toString) ++ "]"
def edgesTxt {σ} (V : GenFan.NFA σ) : String := Id.run do
  let mut out : Array String := #[]
  for i in [0:V.n] do
    for c in [0:4] do
      for j in (V.tr[i]!)[c]! do out := out.push s!"({i}, {COL c}, {j})"
  return ", ".intercalate out.toList

partial def stTxt (items : Array (Nat × Nat)) (lo hi : Nat) : String :=
  if hi - lo == 0 then ".nil"
  else if hi - lo == 1 then let (i, m) := items[lo]!; s!"(.leaf {i} [{m}])"
  else let mid := (lo + hi) / 2; s!"(.node {items[mid]!.1} {stTxt items lo mid} {stTxt items mid hi})"

def symDataText : String := Id.run do
  let V0 := G0; let VA := Vall
  let Wt := GenFan.traceNfa VA; let Gt := GenFan.traceNfa V0
  let mut tabF : Array String := #[]
  for i in [0:Wt.names.size] do
    if let some (v, c) := Wt.names[i]! then tabF := tabF.push s!"({v}, {COL c}, {i})"
  let mut rows : Array (Nat × Nat) := #[]
  for gi in [0:Gt.names.size] do
    if let some (v, c) := Gt.names[gi]! then rows := rows.push (gi, 32 * v + c)
  let names := ", ".intercalate (V0.names.toList.map fun s => "\"" ++ g0name s ++ "\"")
  return s!"import FourColorGeometry.Sym.FrK
import FourColorGeometry.Sym.Join
/-! Franklin family (text built by generators/GenFr.lean): the extension automaton `V0` ({V0.n} states, Lean frame order
s t s (x r)^m x), the contract-word automaton `Vall` (c0 c2 c0 (x c0)^m x, m >= 2, x != c0), and the forward /
backward tables linking them to the trace automata `FrK.W` / `FrK.G` of the Kempe certificate (skip letter c1).
Untrusted data: every fact about it is checked by the kernel. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace FourColor.Sym.FrK
open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse FourColor.Sym.Quot
def V0E : Edges := [{edgesTxt V0}]
def V0 : VA := ⟨V0E, {pyList (V0.start.qsort (· < ·))}, {pyList V0.accSet}⟩
def VallE : Edges := [{edgesTxt VA}]
def Vall : VA := ⟨VallE, {pyList (VA.start.qsort (· < ·))}, {pyList VA.accSet}⟩
def tabF : List (ℕ × Color × ℕ) := [{", ".intercalate tabF.toList}]
def tabB : ST := {stTxt rows 0 rows.size}
def K0 : KA := ⟨.nil, []⟩
def cls : Cls := ⟨Vall, 1, V0, 1⟩
theorem fwdOK : FwdOK cls.Vf W Ws {Wt.fin} tabF := by decide +kernel
theorem bwdOK : ckBwd (kOrc V0 cls.h K0 .nil) G Gs {Gt.fin} tabB = true := by decide +kernel
theorem gf_not_start : {Gt.fin} ∉ Gs := by decide +kernel
/-- names of the states of `V0` (for the soundness proof) -/
def nameL : List String := [{names}]
end FourColor.Sym.FrK
"

def loadFr : IO Out := do
  let (inTxt, cTxt) ← certText
  IO.ofExcept (compute inTxt cTxt)

syntax (name := frdata) "fr_step_data" : command
@[command_elab frdata] def elabFrData : CommandElab := fun _ => do
  let t0 ← IO.monoMsNow
  let o ← loadFr
  liftCoreM (addAll o (← getCurrNamespace))
  let t1 ← IO.monoMsNow
  elabText (files o 2).treeBody
  logInfo m!"fr_step_data: {o.C.size} summaries, {o.A.size} atoms; generate+add {t1-t0} ms, tree {(← IO.monoMsNow)-t1} ms"

syntax (name := frpart) "fr_step_part " num : command
@[command_elab frpart] def elabFrPart : CommandElab := fun stx => do
  let o ← loadFr
  elabText (partJobs (files o 2) stx[1].isNatLit?.get!)

syntax (name := frfinal) "fr_step_final" : command
@[command_elab frfinal] def elabFrFinal : CommandElab := fun _ => do
  let o ← loadFr
  elabText (files o 2).finalBody

syntax (name := frsym) "fr_sym_data" : command
@[command_elab frsym] def elabFrSym : CommandElab := fun _ => do
  let body := "\n".intercalate ((symDataText.splitOn "\n").filter fun l => !l.startsWith "import ")
  elabText body

end GenFr

module

public import Wheels.Auto
public import Fam.Gen.Cmd
public meta import Fam.Gen.Cmd
public meta import Gen.Wheel
public meta import Wheels.Auto

/-!
# The command that proves one kind of wheel

`wheel_leads k` defines the automata and the steps of the kind `k` in the current namespace, and proves `leads`: the ring words of the
contracted map lead to words that the automaton `V0` accepts; and `lab_ok`: the states of `V0` can be labelled, so these words extend.
-/

public meta section

namespace Wheels.Gen
open Lean Elab Command Search Fam.Gen
open Fam (Color)

deriving instance ToExpr for Color
deriving instance ToExpr for Lab

def labOf : List ℕ → Lab
  | [0, h, l] => .start (.of h) (.of l)
  | [1, h, l, p, x] => .at_ (.of h) (.of l) (.of p) (.of x)
  | [2, h, l, s] => .in_ (.of h) (.of l) (.of s)
  | _ => .fin

syntax "wheel_leads" ident ident : command
set_option hygiene false in
elab_rules : command
  | `(wheel_leads $k $e) => do
    let k ← match k.getId with
      | `pair => pure Gen.Wheel.Kind.pair
      | `oneOdd => pure Gen.Wheel.Kind.oneOdd
      | `oneEven => pure Gen.Wheel.Kind.oneEven
      | `six => pure Gen.Wheel.Kind.six
      | n => throwError "wheel_leads: no kind {n}"
    let A := Gen.Wheel.ext k
    let G := forget A
    let (W, cls) := Gen.Wheel.steps k
    let K := if W.isEmpty then ⟨1, #[#[-1, -1, -1, -1]], #[-1]⟩ else kbuild cls (W.map (·.w))
    litFrame G K W
    litCover (Gen.Wheel.words k) G K
    lit `lab (toTypeExpr (List Lab)) (toExpr (A.names.toList.map labOf))
    checkCover
    for i in [0:W.size] do
      match stepTab cls G W K comp i with
      | .ok t => litStep i t
      | .error e => throwError "wheel_leads: step {i}: {e}"
    joinSteps (W.map fun j => (j.w.level, j.w.split, [], [])).toList
    elabCommand (← `(theorem $(idS "lab_ok") : labelled $(mkIdent (`Wheels.End ++ e.getId)) V0 lab = true := by decide +kernel))

end Wheels.Gen

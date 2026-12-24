module

public meta import Lean.Elab.Tactic.Basic

public meta section
open Lean Meta Elab Tactic
/-- close `a = b` by `Eq.refl b`, checked by the kernel only -/
elab "krfl" : tactic => do
  let g ← getMainGoal
  let some (α, _, b) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α b)

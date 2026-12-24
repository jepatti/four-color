module

public import Lemmas.Game2
public import Mathlib.Tactic.Eval
public meta import Gen

@[expose] public section

/-!
# The winning strategy for Theorem 4

`Gen.Game.solve` plays the game out during the build and returns a strategy of 75 positions; the kernel checks it here.
-/

namespace Traces

open Lean Elab Term in
/-- the strategy found by the search -/
elab "strategy%" : term => return toExpr (← Gen.Game.solve)

def strategy : List (ℕ × ℕ × List (List ℕ) × List (List ℕ × List (List (List ℕ))) × List (ℕ × List (Bool × ℕ)) ×
    List ((Bool × ℕ) × (List (Bool × ℕ) × ℕ))) := strategy%

/-- the strategy, with numbers read as colors -/
def cert7 : List GSt := strategy.map fun (a, b, P, G, t, e) =>
  ⟨a, b, P.map (·.map .of), G.map fun (x, F) => (x.map .of, F.map (·.map (·.map .of))), t, e⟩

theorem cert7_ok : certOK2 cert7 = true := by decide +kernel

end Traces

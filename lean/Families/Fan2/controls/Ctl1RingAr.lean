import FourColorGeometry.Flip.FanEvenAllN
namespace FourColor
/-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false). -/
-- ring-arity tracker must reject the one-step program [Y] (arities [2,2,2])
theorem ctl_ringAr : ∀ a ∈ ringAr [.Y], 3 ≤ a ∧ a ≤ 6 := by decide

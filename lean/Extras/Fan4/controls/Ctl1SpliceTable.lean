import FourColorGeometry.StromquistFan
namespace FourColor.Stromquist
open Color
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- forget that v0 touches v3 (drop a ≠ p + q from the 2-extension relation): the fan-splice table fails
def r0bad (a b p q r : Color) : Bool :=
  decide (a ≠ 0 ∧ b ≠ 0 ∧ p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 ∧ a ≠ p ∧ a + b = p + q + r)
def rel2bad : List Color → List Color → Bool
  | [p, q, r], [a, b] => r0bad a b p q r
  | _, _ => false
theorem ctl_splice : FC 3 2 rel2bad wit2Table = true := by decide +kernel

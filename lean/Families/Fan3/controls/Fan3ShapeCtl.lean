import FourColorGeometry.Fan3N.F3Shape
/-! Negative controls for the shape lemmas (`Fan3Shape.shape`): a wrong hub degree, one pentagon too many in the
run, and two ring vertices in place of three each make the check return false. -/
namespace FourColor.Fan3Shape
open Shape
theorem ctl_hub : fan3Shape (fan3N 8) 9 = false := by decide +kernel
theorem ctl_run : HasHub (fan3N 8) 8 ([0, 0, 0] ++ List.replicate 6 5) = false := by decide +kernel
theorem ctl_ring : HasHub (fan3N 8) 8 ([0, 0] ++ List.replicate 6 5) = false := by decide +kernel
end FourColor.Fan3Shape

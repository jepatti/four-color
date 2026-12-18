import FourColorGeometry.H6.Shape
/-! Negative controls for the shape lemmas (`H6Shape.shape`): a wrong hub degree, a run with one pentagon too
many, and a run with the hexagon moved off the ring side each make the check return false. -/
namespace FourColor.H6Shape
open Shape
theorem ctl_hub : h6Shape (h6U 7) 8 = false := by decide +kernel
theorem ctl_run : HasHub (h6U 8) 8 ([0, 0, 0, 6] ++ List.replicate 5 5) = false := by decide +kernel
theorem ctl_order : HasHub (h6U 8) 8 [0, 0, 6, 0, 5, 5, 5, 5] = false := by decide +kernel
end FourColor.H6Shape

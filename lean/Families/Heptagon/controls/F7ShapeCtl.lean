import FourColorGeometry.F7Low.Shape
/-! Negative controls for the shape lemmas (`F7Low.shape5..7`, `shape_prog`): a wrong hub degree, one pentagon too
many in the hub's run, the heptagon on the wrong side of the ring vertices, and the hub-5 member claimed at hub 6
each make the check return false. -/
namespace FourColor.F7Low
open Shape
theorem ctl_hub : f7Shape (f7Prog 1) 8 = false := by decide +kernel
theorem ctl_run : HasHub (f7Prog 0) 8 ([0, 0, 0, 7] ++ List.replicate 5 5) = false := by decide +kernel
theorem ctl_order : HasHub (f7Prog 0) 8 [0, 0, 7, 0, 5, 5, 5, 5] = false := by decide +kernel
theorem ctl_low : f7Shape f7Low5.prog 6 = false := by decide +kernel
end FourColor.F7Low

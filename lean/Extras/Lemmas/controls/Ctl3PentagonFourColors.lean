import FourColorGeometry.StromquistFan
namespace FourColor.Stromquist
open Color
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- A ring coloring of the Pentagon that uses all four colors (vertex colors 0 1 2 3 1) extends.
theorem ctl_pent : pentB [.c1, .c3, .c1, .c2, .c1] = true := by decide

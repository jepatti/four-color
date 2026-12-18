import FourColorGeometry.StromquistReplace
namespace FourColor.Stromquist
open Color
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- The greedy chromogram behind the universal open set matches proper traces only; a trace with
-- nonzero sum (c2 + c3 + c2 = c3) has no matching greedy chromogram.
theorem ctl_grd : matchg [] [.c2, .c3, .c2] (grd none [.c2, .c3, .c2]) = true := by decide

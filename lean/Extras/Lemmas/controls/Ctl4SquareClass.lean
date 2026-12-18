import FourColorGeometry.StromquistOneFan
namespace FourColor.Stromquist
open Color
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- Claims that {v0, v2} is not the color-0 class of the ring coloring 0 1 0 1; it is.
theorem ctl_square : classB c0 (vcs 0 [.c1, .c1, .c1, .c1]) [true, false, true, false] = false := by
  decide

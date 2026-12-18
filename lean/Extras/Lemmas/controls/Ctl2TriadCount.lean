import FourColorGeometry.StromquistTriad
namespace FourColor.Stromquist
open Color ValencyLowering
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- The Triad has 84 extending ring traces, not 83.
theorem ctl_count : ((words 6).filter triadB).length = 83 := by decide +kernel

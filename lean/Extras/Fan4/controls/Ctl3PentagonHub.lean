import FourColorGeometry.StromquistPort
namespace FourColor.StromquistPort
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- drop one hub edge (x5–x2) of the Pentagon program: ring colorings with four colors appear
set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem ctl_pent : ∀ x0 x1 x2 x3 x4 x5 : Color, x1 ≠ x0 → x1 ≠ x5 → x1 ≠ x2 → x0 ≠ x4 →
    x0 ≠ x5 → x4 ≠ x3 → x4 ≠ x5 → x5 ≠ x3 → x3 ≠ x2 →
    Stromquist.pentB (trace [x2, x1, x0, x4, x3]) = true := by decide +kernel

import FourColorGeometry.Flip.FanEvenAllN
namespace FourColor
/-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false). -/
-- radius-2 check must reject the hub-12 fan with two extra Y steps
theorem ctl_radius2 : cpradius2 (fanProg 12 ++ [.Y, .Y]) (cpksize (fanProg 12 ++ [.Y, .Y])) = true := by decide

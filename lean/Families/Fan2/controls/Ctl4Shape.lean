import FourColorGeometry.Fan.FanShape
namespace FourColor.FanShape
open Shape
/-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false). -/
-- the shape check must reject a run with one pentagon too many round the hub of `fanProg 8`
theorem ctl_shape : HasHub (fanProg 8) 8 ([0, 0] ++ List.replicate 7 5) = true := by decide
end FourColor.FanShape

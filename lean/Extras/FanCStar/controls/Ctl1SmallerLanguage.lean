import FourColorGeometry.FanCStarControlDef
namespace FourColor.FanCStar
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- Same generator on a strictly smaller language (each absorbed five takes a color not among its
-- four neighbors): some root loop has no fixed point, so that set misses a diagram.
set_option maxRecDepth 1000000 in
theorem ctl_bad : rootsB certBad = true := by decide
end FourColor.FanCStar

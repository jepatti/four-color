import FourColorGeometry.StromquistPort
namespace FourColor.StromquistPort
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- the step H :: R 2 :: Y (wrong rotation) is not a 2-extension: its edges do not have the new5 shape
theorem ctl_rot : cpE (.H :: .R 2 :: .Y :: [.R 1, .Y, .Y]) =
    new5 4 ++ (cpE [.R 1, .Y, .Y]).map (Prod.map (fR 4) (fR 4)) := by decide

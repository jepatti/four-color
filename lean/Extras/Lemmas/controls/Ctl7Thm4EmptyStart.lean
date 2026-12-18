import FourColorGeometry.StromquistGameCert2
namespace FourColor
namespace Stromquist
open Color
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- Claims that the Theorem 4 certificate still passes the check with the initial pattern set emptied.
set_option maxRecDepth 100000 in
theorem ctl_empty_start :
    certOK2 (cert7.mapIdx fun i s => if i = 0 then { s with P := [] } else s) = true := by decide
end Stromquist
end FourColor

import FourColorGeometry.FanCStarCert
namespace FourColor.FanCStar
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- Without its first item the list is no longer certified closed: the recorded dominators are gone.
theorem ctl_shift : chkRange certS.tail 0 10 = true := by decide
end FourColor.FanCStar

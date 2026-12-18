import FourColorGeometry.FanCStarCert

/-! Kernel check of the closure, items 0 to 139 as left factor (blocks of ten). -/

namespace FourColor
namespace FanCStar

theorem ck_0 : chkRange certS 0 10 = true := by decide +kernel
theorem ck_10 : chkRange certS 10 10 = true := by decide +kernel
theorem ck_20 : chkRange certS 20 10 = true := by decide +kernel
theorem ck_30 : chkRange certS 30 10 = true := by decide +kernel
theorem ck_40 : chkRange certS 40 10 = true := by decide +kernel
theorem ck_50 : chkRange certS 50 10 = true := by decide +kernel
theorem ck_60 : chkRange certS 60 10 = true := by decide +kernel
theorem ck_70 : chkRange certS 70 10 = true := by decide +kernel
theorem ck_80 : chkRange certS 80 10 = true := by decide +kernel
theorem ck_90 : chkRange certS 90 10 = true := by decide +kernel
theorem ck_100 : chkRange certS 100 10 = true := by decide +kernel
theorem ck_110 : chkRange certS 110 10 = true := by decide +kernel
theorem ck_120 : chkRange certS 120 10 = true := by decide +kernel
theorem ck_130 : chkRange certS 130 10 = true := by decide +kernel

end FanCStar
end FourColor

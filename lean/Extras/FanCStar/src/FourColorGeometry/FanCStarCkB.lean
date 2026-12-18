import FourColorGeometry.FanCStarCert

/-! Kernel check of the closure, items 140 to 272 as left factor (blocks of ten). -/

namespace FourColor
namespace FanCStar

theorem ck_140 : chkRange certS 140 10 = true := by decide +kernel
theorem ck_150 : chkRange certS 150 10 = true := by decide +kernel
theorem ck_160 : chkRange certS 160 10 = true := by decide +kernel
theorem ck_170 : chkRange certS 170 10 = true := by decide +kernel
theorem ck_180 : chkRange certS 180 10 = true := by decide +kernel
theorem ck_190 : chkRange certS 190 10 = true := by decide +kernel
theorem ck_200 : chkRange certS 200 10 = true := by decide +kernel
theorem ck_210 : chkRange certS 210 10 = true := by decide +kernel
theorem ck_220 : chkRange certS 220 10 = true := by decide +kernel
theorem ck_230 : chkRange certS 230 10 = true := by decide +kernel
theorem ck_240 : chkRange certS 240 10 = true := by decide +kernel
theorem ck_250 : chkRange certS 250 10 = true := by decide +kernel
theorem ck_260 : chkRange certS 260 10 = true := by decide +kernel
theorem ck_270 : chkRange certS 270 3 = true := by decide +kernel

end FanCStar
end FourColor

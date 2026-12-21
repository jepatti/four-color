import FCT.Thom.CtlGen
-- MUST FAIL: the torus map has seven faces, not six.
open FCT.Thom.Ctl in
theorem ctl_hw_six : hwR.card = 6 := by decide +kernel

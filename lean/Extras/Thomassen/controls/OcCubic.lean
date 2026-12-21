import FCT.Thom.CtlGen
-- MUST FAIL: every corner of the octahedron has degree 4, so it is not cubic.
open FCT.Thom.Ctl in
theorem ctl_oc_cubic : ∀ z, oc.n (oc.n (oc.n z)) = z := by decide +kernel

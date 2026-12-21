import FCT.Thom.CtlGen
-- MUST FAIL: the torus map is not planar (Euler's count is 44, not 42), so the planarity proof
-- that works for the tetrahedron cannot go through: every step is the one in hw_not_planar, and the
-- last line fails because the counts give 44, not 42.
set_option maxHeartbeats 0 in
open FCT FCT.Map FCT.Thom.Ctl FCT.Thom.Cn in
theorem ctl_hw_planar : hw.Planar := by
  have h1 := components_reach hw 0 42 (by decide +kernel)
  have h2 := orbits_fix hw.e (jMin hw.e) (by decide +kernel)
  have h3 := orbits_fix hw.n (jMin hw.n) (by decide +kernel)
  have h4 := orbits_fix hw.f (jMin hw.f) hw_cF
  have c2 : (Finset.univ.filter fun x => hw.e^[jMin hw.e x] x = x).card = 21 := by decide +kernel
  have c3 : (Finset.univ.filter fun x => hw.n^[jMin hw.n x] x = x).card = 14 := by decide +kernel
  have c4 : (Finset.univ.filter fun x => hw.f^[jMin hw.f x] x = x).card = 7 := by decide +kernel
  unfold Map.Planar
  rw [h1, h2, h3, h4, c2, c3, c4, Nat.card_eq_fintype_card, Fintype.card_fin]

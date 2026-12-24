import Thomassen.Cut2

/-!
# The near piece of a 2-ring, for any plain planar bridgeless connected map

Generic copy of the near-piece lemmas of `Cut2.lean` (there they assume the class `N` at the
root `ρ`): the piece `HN G w w'` (contract ring edge `w`, keep the far end of `w'`) has the nodes of
the near side of `G`, with the dart `w'` renamed `w` (`scP_iff`), and faces restricted.
-/

set_option linter.unusedSectionVars false

namespace FCT.Thom.Pc

open Equiv Function FCT FCT.Map FCT.Thom Zoo.Thomassen Relation

variable {E : Type} [Fintype E] [DecidableEq E] {H : Map E}

theorem n_neB (hb : H.Bridgeless) (u : E) : H.n u ≠ u := fun h =>
  not_face_n hb u (by rw [h])

section Basic
variable (hp : H.Plain) (hb : H.Bridgeless) (hP : H.Planar) {w w' : E} (hW : H.f.SameCycle w w')
  (hww : w ≠ w') (hX2 : H.f.SameCycle (H.e w) (H.e w'))
include hp hb hP hW hww hX2

theorem c_hX : ∀ i j, i < 2 → j < 2 → (rx w (H.e w') i = rx w (H.e w') j ∨
    rx w (H.e w') i = H.e (rx w (H.e w') j)) → i = j :=
  r2_hX hp hb hW hww hX2
theorem c_hF : ∀ i j, i < 2 → j < 2 →
    H.f.SameCycle (rx w (H.e w') i) (rx w (H.e w') j) → i = j :=
  r2_hF hp hb hW hww hX2
theorem c_hR : ∀ i, i < 2 →
    H.f.SameCycle (H.e (rx w (H.e w') i)) (rx w (H.e w') ((i + 1) % 2)) :=
  r2_hR hp hb hW hww hX2

theorem c_x0 : Kr H w w' w := by
  have := side_x hp (c_hX hp hb hP hW hww hX2) (c_hF hp hb hP hW hww hX2)
    (c_hR hp hb hP hW hww hX2) (i := 0) (by omega)
  simpa using this
theorem c_x1 : Kr H w w' (H.e w') := by
  have := side_x hp (c_hX hp hb hP hW hww hX2) (c_hF hp hb hP hW hww hX2)
    (c_hR hp hb hP hW hww hX2) (i := 1) (by omega)
  simpa using this
theorem c_ex0 : ¬ Kr H w w' (H.e w) := by
  have := side_ex hp le_rfl (c_hX hp hb hP hW hww hX2) (c_hF hp hb hP hW hww hX2)
    (c_hR hp hb hP hW hww hX2) hP (i := 0) (by omega)
  simpa using this
theorem c_ex1 : ¬ Kr H w w' w' := by
  have := side_ex hp le_rfl (c_hX hp hb hP hW hww hX2) (c_hF hp hb hP hW hww hX2)
    (c_hR hp hb hP hW hww hX2) hP (i := 1) (by omega)
  simpa [(hp w').1] using this

theorem c_ncl : H.NClosed (Kr H w w') := side_nclosed

theorem c_e {z : E} (hz : ¬ (z = w ∨ z = H.e w ∨ z = w' ∨ z = H.e w')) :
    Kr H w w' (H.e z) ↔ Kr H w w' z :=
  side_e hp (c_hX hp hb hP hW hww hX2) (by rw [inX_r2 hp]; exact hz)

theorem c_cut {z : E} (h1 : Kr H w w' z) (h2 : ¬ Kr H w w' (H.e z)) : z = w ∨ z = H.e w' := by
  by_contra h
  have hz : ¬ (z = w ∨ z = H.e w ∨ z = w' ∨ z = H.e w') := by
    rintro (h' | h' | h' | h')
    · exact h (Or.inl h')
    · exact c_ex0 hp hb hP hW hww hX2 (h' ▸ h1)
    · exact c_ex1 hp hb hP hW hww hX2 (h' ▸ h1)
    · exact h (Or.inr h')
  exact h2 ((c_e hp hb hP hW hww hX2 hz).2 h1)

theorem c_cut' {z : E} (h1 : ¬ Kr H w w' z) (h2 : Kr H w w' (H.e z)) : z = H.e w ∨ z = w' := by
  rcases c_cut hp hb hP hW hww hX2 h2 (by rwa [(hp z).1]) with h | h
  · left; rw [← h, (hp z).1]
  · right; have := congrArg H.e h; rwa [(hp z).1, (hp w').1] at this

theorem c_nsc {u v : E} (hu : H.n.SameCycle u v) : Kr H w w' u ↔ Kr H w w' v := by
  obtain ⟨m, -, rfl⟩ := hu.exists_nat_pow_eq
  clear hu
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, c_ncl hp hb hP hW hww hX2]; exact ih

theorem face_class (u : E) : H.f.SameCycle w u ∨ H.f.SameCycle (H.e w) u ∨
    (∀ v, H.f.SameCycle u v → H.Inner (Kr H w w') v) ∨
    (∀ v, H.f.SameCycle u v → H.Inner (Kc (Kr H w w')) v) := by
  by_cases h0 : H.f.SameCycle w u
  · exact Or.inl h0
  by_cases h1 : H.f.SameCycle (H.e w) u
  · exact Or.inr (Or.inl h1)
  have hz : ∀ j < 2, ¬ H.f.SameCycle (rx w (H.e w') j) u := by
    intro j hj h
    interval_cases j
    · exact h0 h
    · exact h1 (hX2.trans h)
  rcases face_side hp (c_hX hp hb hP hW hww hX2)
      (nonring (le_refl 2) (c_hR hp hb hP hW hww hX2) hz) with h | h
  · refine Or.inr (Or.inr (Or.inl fun v hv => ?_))
    obtain ⟨i, rfl⟩ := sc_iter hv; exact h i
  · refine Or.inr (Or.inr (Or.inr fun v hv => ?_))
    obtain ⟨i, rfl⟩ := sc_iter hv; exact h i

end Basic

section Near
variable (hp : H.Plain) (hb : H.Bridgeless) (hP : H.Planar) {w w' : E} (hW : H.f.SameCycle w w')
  (hww : w ≠ w') (hX2 : H.f.SameCycle (H.e w) (H.e w')) (hconn : ∀ z, H.Conn w z)
include hp hb hP hW hww hX2

theorem kn_eclosed : H.EClosed (KN H w w') := by
  intro z; unfold KN
  have hp := hp
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [(hp z).1] at h1; tauto, fun h => h3 (by rw [h]), fun h => h2 ?_⟩
    rw [h, (hp w).1]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [(hp z).1]; tauto, fun h => h3 ?_, fun h => h2 ?_⟩
    · rw [← h, (hp z).1]
    · have := congrArg H.e h; rwa [(hp z).1, (hp w).1] at this

theorem kn_w' : KN H w w' w' :=
  ⟨Or.inr (c_x1 hp hb hP hW hww hX2), hww.symm,
    fun h => hb w (by rw [← h]; exact hW)⟩

theorem kn_of_K {z : E} (hz : Kr H w w' z) (hzw : z ≠ w) : KN H w w' z :=
  ⟨Or.inl hz, hzw, fun h => c_ex0 hp hb hP hW hww hX2 (h ▸ hz)⟩

theorem kn_K {z : E} (hz : KN H w w' z) (hz' : z ≠ w') : Kr H w w' z := by
  by_contra h
  rcases hz.1 with h1 | h1
  · exact h h1
  · rcases c_cut' hp hb hP hW hww hX2 h h1 with h2 | h2
    · exact hz.2.2 h2
    · exact hz' h2

include hconn in
theorem outer_rev :
    H.Outer (ringSide H (rx w' (H.e w)) 2) = fun z => Kr H w w' z ∨ Kr H w w' (H.e z) := by
  have hc : ∀ z, H.Conn w z := hconn
  funext z
  apply propext
  unfold Map.Outer Map.Inner
  rw [side_rev hp hb hW hww hX2 hP hc,
    side_rev hp hb hW hww hX2 hP hc]
  tauto

include hconn in
theorem fr_w : IsFR H.f (fun z => Kr H w w' z ∨ Kr H w w' (H.e z)) w w' := by
  have hW := hW
  have h := fr_ex hp le_rfl (r2_hX hp hb hW.symm hww.symm hX2.symm)
    (r2_hF hp hb hW.symm hww.symm hX2.symm)
    (r2_hR hp hb hW.symm hww.symm hX2.symm) hP (i := 1) (by omega)
  simp only [rx1, (hp w).1, show (1 + 1) % 2 = 0 from rfl, rx0] at h
  rw [outer_rev hp hb hP hW hww hX2 hconn] at h
  have h0 := isFR_frPerm H.f (fun z => Kr H w w' z ∨ Kr H w w' (H.e z)) (x := w)
    (Or.inl (c_x0 hp hb hP hW hww hX2))
  rwa [h] at h0

include hconn in
theorem fr_ew' : IsFR H.f (fun z => Kr H w w' z ∨ Kr H w w' (H.e z)) (H.e w') (H.e w) := by
  have hW := hW
  have h := fr_ex hp le_rfl (r2_hX hp hb hW.symm hww.symm hX2.symm)
    (r2_hF hp hb hW.symm hww.symm hX2.symm)
    (r2_hR hp hb hW.symm hww.symm hX2.symm) hP (i := 0) (by omega)
  simp only [rx0, show (0 + 1) % 2 = 1 from rfl, rx1] at h
  rw [outer_rev hp hb hP hW hww hX2 hconn] at h
  have h0 := isFR_frPerm H.f (fun z => Kr H w w' z ∨ Kr H w w' (H.e z)) (x := H.e w')
    (Or.inl (c_x1 hp hb hP hW hww hX2))
  rwa [h] at h0

end Near

section NearMap
variable (hp : H.Plain) (hb : H.Bridgeless) (hP : H.Planar) {w w' : E} (hW : H.f.SameCycle w w')
  (hww : w ≠ w') (hX2 : H.f.SameCycle (H.e w) (H.e w')) (hconn : ∀ z, H.Conn w z)
include hp hb hP hW hww hX2


theorem kn_nw : KN H w w' (H.n w) :=
  kn_of_K hp hb hP hW hww hX2 ((c_ncl hp hb hP hW hww hX2 w).2 (c_x0 hp hb hP hW hww hX2))
    (n_neB hb w)

include hconn in
theorem nN_nw : ((HN H w w').n.symm ⟨H.n w, kn_nw hp hb hP hW hww hX2⟩ : {z // KN H w w' z}).1
    = w' := by
  classical
  rw [shrink_nsymm hp (kn_eclosed hp hb hP hW hww hX2)]
  refine frPerm_eq _ _ ((kn_eclosed hp hb hP hW hww hX2 _).2 (kn_nw hp hb hP hW hww hX2)) ?_
  refine fr_prepend H.f _ _ (fun z hz => hz.1) ?_ ?_ (kn_w' hp hb hP hW hww hX2)
  · rw [f_e_eq]; simp [KN]
  · rw [f_e_eq]; simpa using fr_w hp hb hP hW hww hX2 hconn

theorem kn_ninv_w : KN H w w' (H.n.symm w) :=
  kn_of_K hp hb hP hW hww hX2
    ((c_nsc hp hb hP hW hww hX2 (sc_ninv_self w)).1 (c_x0 hp hb hP hW hww hX2))
    (fun h => n_neB hb w (by conv_lhs => rw [← h]
                             simp))

include hconn in
theorem nN_w' : ((HN H w w').n.symm ⟨w', kn_w' hp hb hP hW hww hX2⟩ : {z // KN H w w' z}).1
    = H.n.symm w := by
  classical
  rw [shrink_nsymm hp (kn_eclosed hp hb hP hW hww hX2)]
  have hs : KN H w w' (H.e w') := (kn_eclosed hp hb hP hW hww hX2 _).2 (kn_w' hp hb hP hW hww hX2)
  refine frPerm_eq _ _ hs ?_
  have := fr_append H.f _ (KN H w w') (fun z hz => hz.1) (fr_ew' hp hb hP hW hww hX2 hconn)
    (by simp [KN]) (by rw [f_e_eq]; exact kn_ninv_w hp hb hP hW hww hX2)
  rwa [f_e_eq] at this

theorem sgN_K (z : {z // KN H w w' z}) : Kr H w w' (sgN w w' z) := by
  unfold sgN; split_ifs with h
  · exact c_x0 hp hb hP hW hww hX2
  · exact kn_K hp hb hP hW hww hX2 z.2 h

theorem sgN_face (z : {z // KN H w w' z}) : H.f.SameCycle z.1 (sgN w w' z) := by
  unfold sgN; split_ifs with h
  · rw [h]; exact hW.symm
  · exact Perm.SameCycle.refl _ _

theorem sgN_inj {z z' : {z // KN H w w' z}} (h : sgN w w' z = sgN w w' z') : z = z' := by
  unfold sgN at h
  apply Subtype.ext
  split_ifs at h with h1 h2 h2
  · rw [h1, h2]
  · exact absurd h.symm z'.2.2.1
  · exact absurd h z.2.2.1
  · exact h

theorem sgN_of_ne {z : {z // KN H w w' z}} (h : z.1 ≠ w') : sgN w w' z = z.1 := ite_eq_right h

theorem K_ne_w' {u : E} (hu : Kr H w w' u) : u ≠ w' := fun h =>
  c_ex1 hp hb hP hW hww hX2 (h ▸ hu)

include hconn in
theorem sgN_n (z : {z // KN H w w' z}) :
    sgN w w' ((HN H w w').n.symm z) = H.n.symm (sgN w w' z) := by
  classical
  by_cases h1 : z.1 = w'
  · have : z = ⟨w', kn_w' hp hb hP hW hww hX2⟩ := Subtype.ext h1
    subst this
    have hK1 : Kr H w w' (H.n.symm w) :=
      (c_nsc hp hb hP hW hww hX2 (sc_ninv_self w)).1 (c_x0 hp hb hP hW hww hX2)
    have hne := K_ne_w' hp hb hP hW hww hX2 hK1
    rw [sgN_of_ne hp hb hP hW hww hX2 (by rw [nN_w' hp hb hP hW hww hX2 hconn]; exact hne),
      nN_w' hp hb hP hW hww hX2 hconn]
    simp [sgN]
  have hK := kn_K hp hb hP hW hww hX2 z.2 h1
  by_cases h2 : z.1 = H.n w
  · have : z = ⟨H.n w, kn_nw hp hb hP hW hww hX2⟩ := Subtype.ext h2
    subst this
    rw [sgN_of_ne hp hb hP hW hww hX2 h1]
    unfold sgN; rw [ite_eq_left (nN_nw hp hb hP hW hww hX2 hconn)]; simp
  have hK' : Kr H w w' (H.n.symm z.1) := (c_nsc hp hb hP hW hww hX2 (sc_ninv_self _)).1 hK
  have hkn : KN H w w' (H.n.symm z.1) := kn_of_K hp hb hP hW hww hX2 hK'
    (fun h => h2 (by have := congrArg H.n h; simpa using this))
  have hl := shrink_ninv_local hp (kn_eclosed hp hb hP hW hww hX2) z hkn
  rw [sgN_of_ne hp hb hP hW hww hX2 h1, sgN_of_ne hp hb hP hW hww hX2
    (by rw [hl]; exact K_ne_w' hp hb hP hW hww hX2 hK'), hl]

include hconn in
theorem sgN_pow (z : {z // KN H w w' z}) (m : ℕ) :
    sgN w w' (((HN H w w').n.symm ^ m) z) = (H.n.symm ^ m) (sgN w w' z) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Perm.mul_apply, sgN_n hp hb hP hW hww hX2 hconn, ih, pow_succ',
      Perm.mul_apply]

include hconn in
theorem scN_iff (z z' : {z // KN H w w' z}) :
    (HN H w w').n.SameCycle z z' ↔ H.n.SameCycle (sgN w w' z) (sgN w w' z') := by
  rw [← Perm.sameCycle_inv, ← Perm.sameCycle_inv (f := H.n)]
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    refine ⟨m, ?_⟩
    rw [zpow_natCast, ← hm]
    exact (sgN_pow hp hb hP hW hww hX2 hconn z m).symm
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    refine ⟨m, ?_⟩
    rw [zpow_natCast]
    apply sgN_inj hp hb hP hW hww hX2
    rw [← hm]; exact sgN_pow hp hb hP hW hww hX2 hconn z m


end NearMap

section Adj
variable (hp : H.Plain) (hb : H.Bridgeless) (hP : H.Planar) {w w' : E} (hW : H.f.SameCycle w w')
  (hww : w ≠ w') (hX2 : H.f.SameCycle (H.e w) (H.e w'))
include hp hb hP hW hww hX2

theorem rf_of {u v : E} (huv : H.f.SameCycle u v) (hu : ¬ H.Inner (Kr H w w') u)
    (hv : ¬ H.Inner (Kc (Kr H w w')) v) : H.f.SameCycle w u ∨ H.f.SameCycle (H.e w) u := by
  rcases face_class hp hb hP hW hww hX2 u with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (h u (Perm.SameCycle.refl _ _)) hu
  · exact absurd (h v huv) hv

theorem edge_ring {x y z : E} (hx : H.f.SameCycle w x ∨ H.f.SameCycle (H.e w) x)
    (hy : H.f.SameCycle w y ∨ H.f.SameCycle (H.e w) y) (hxz : H.f.SameCycle x z)
    (hyz : H.f.SameCycle y (H.e z)) :
    (H.f.SameCycle w x ∧ H.f.SameCycle (H.e w) y) ∨
      (H.f.SameCycle (H.e w) x ∧ H.f.SameCycle w y) := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hb z (((hx.trans hxz).symm.trans hy).trans hyz)).elim
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · exact (hb z (((hx.trans hxz).symm.trans hy).trans hyz)).elim

theorem inner_K_not {z : E} (h : H.Inner (Kr H w w') z) : ¬ H.Inner (Kc (Kr H w w')) z :=
  fun h' => h'.1 h.1
theorem inner_Kc_not {z : E} (h : H.Inner (Kc (Kr H w w')) z) : ¬ H.Inner (Kr H w w') z :=
  fun h' => h.1 h'.1


end Adj

section Class
variable (hp : H.Plain) (hb : H.Bridgeless) (hP : H.Planar) {w w' : E} (hW : H.f.SameCycle w w')
  (hww : w ≠ w') (hX2 : H.f.SameCycle (H.e w) (H.e w')) (hconn : ∀ z, H.Conn w z)
include hp hb hP hW hww hX2 hconn

/-- The piece is in the class at a root `r` once the near side of `G` is cubic away from the node
of `sgN r` and that node is unpinched. -/
theorem classN_piece (r : {z // KN H w w' z})
    (hcub : ∀ z, Kr H w w' z → ¬ H.n.SameCycle (sgN w w' r) z → H.n (H.n (H.n z)) = z)
    (hun : ∀ z z', Kr H w w' z → Kr H w w' z' → H.n.SameCycle (sgN w w' r) z →
      H.n.SameCycle (sgN w w' r) z' → H.f.SameCycle z z' → z = z') :
    ClassN (HN H w w') r := by
  classical
  have hcub' : ∀ z : {z // KN H w w' z}, ¬ (HN H w w').n.SameCycle r z →
      (HN H w w').n ((HN H w w').n ((HN H w w').n z)) = z := by
    intro z hz
    rw [scN_iff hp hb hP hW hww hX2 hconn] at hz
    have hc := (cube_symm _ _).1 (hcub _ (sgN_K hp hb hP hW hww hX2 z) hz)
    rw [cube_symm]
    apply sgN_inj hp hb hP hW hww hX2
    rw [sgN_n hp hb hP hW hww hX2 hconn, sgN_n hp hb hP hW hww hX2 hconn,
      sgN_n hp hb hP hW hww hX2 hconn, hc]
  refine classN_shrink_base hp (kn_eclosed hp hb hP hW hww hX2) hP hb
    hcub' (fun z z' h1 h2 h => sgN_inj hp hb hP hW hww hX2 ?_)
  rw [scN_iff hp hb hP hW hww hX2 hconn] at h1 h2
  exact hun _ _ (sgN_K hp hb hP hW hww hX2 z) (sgN_K hp hb hP hW hww hX2 z') h1 h2
    (((sgN_face hp hb hP hW hww hX2 z).symm.trans h).trans (sgN_face hp hb hP hW hww hX2 z'))

theorem adjOK_P {V0 : Type} [DecidableEq V0] {Adj0 : V0 → V0 → Prop} {φ : E → V0}
    (hA : AdjOK Adj0 H φ) : AdjOK Adj0 (HN H w w') (fun z => φ z.1) := by
  classical
  have kw' := kn_w' hp hb hP hW hww hX2
  have kew' : KN H w w' (H.e w') := (kn_eclosed hp hb hP hW hww hX2 _).2 kw'
  have notIc : ∀ {x}, KN H w w' x → ¬ H.Inner (Kc (Kr H w w')) x := fun hx h => by
    rcases hx.1 with h1 | h1
    · exact h.1 h1
    · exact h.2 h1
  refine adjOK_shrink hp (kn_eclosed hp hb hP hW hww hX2) hA
    (fun x y hx hy z hxz hyz => ?_)
  by_cases hz : KN H w w' z
  · exact ⟨z, hz, hxz, hyz⟩
  have pick : (H.f.SameCycle w x ∧ H.f.SameCycle (H.e w) y) ∨
      (H.f.SameCycle (H.e w) x ∧ H.f.SameCycle w y) := by
    by_cases hzw : z = w
    · subst hzw; exact Or.inl ⟨hxz.symm, hyz.symm⟩
    by_cases hzew : z = H.e w
    · subst hzew; rw [(hp w).1] at hyz; exact Or.inr ⟨hxz.symm, hyz.symm⟩
    have hI : H.Inner (Kc (Kr H w w')) z := by
      unfold KN at hz; unfold Map.Inner Kc; push Not at hz
      by_contra h; push Not at h
      by_cases h1 : Kr H w w' z
      · exact hzew (hz (Or.inl h1) hzw)
      · exact hzew (hz (Or.inr (h h1)) hzw)
    have hIe : H.Inner (Kc (Kr H w w')) (H.e z) := by
      unfold Map.Inner Kc at hI ⊢; rw [(hp z).1]; exact hI.symm
    have rx := rf_of hp hb hP hW hww hX2 hxz.symm (inner_Kc_not hp hb hP hW hww hX2 hI)
      (notIc hx)
    have ry := rf_of hp hb hP hW hww hX2 hyz.symm (inner_Kc_not hp hb hP hW hww hX2 hIe)
      (notIc hy)
    exact edge_ring hp hb hP hW hww hX2 (rx.imp (·.trans hxz.symm) (·.trans hxz.symm))
      (ry.imp (·.trans hyz.symm) (·.trans hyz.symm)) hxz hyz
  rcases pick with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨w', kw', h1.symm.trans hW, h2.symm.trans hX2⟩
  · refine ⟨H.e w', kew', h1.symm.trans hX2, ?_⟩
    rw [(hp w').1]; exact h2.symm.trans hW

end Class

end FCT.Thom.Pc

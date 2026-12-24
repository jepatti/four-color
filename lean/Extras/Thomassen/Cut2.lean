import Thomassen.Ring2

/-!
# Case 1a: `W = face (n ρ)` shares two edges with a face `X`

Cut along the 2-ring `(W, X)`.  The far piece keeps the far side plus the ring edges (its root
node is the degree-2 hub `W | X`); the near piece keeps the near side, with the ring edge `w`
contracted, so its nodes are exactly the near-side nodes of `H` (one dart renamed).
`Dec.chord` glues the two goals.
-/

set_option linter.unusedSectionVars false

namespace FCT.Thom

open Equiv Function FCT FCT.Map Zoo.Thomassen Relation

variable {E : Type} [Fintype E] [DecidableEq E] {H : Map E} {ρ : E}

/-- The near side of the ring `(w, e w')`. -/
abbrev Kr (H : Map E) (w w' : E) : E → Prop := ringSide H (rx w (H.e w')) 2

theorem inX_r2 (hp : H.Plain) (a b z : E) :
    H.InX (rx a (H.e b)) 2 z ↔ (z = a ∨ z = H.e a ∨ z = b ∨ z = H.e b) := by
  constructor
  · rintro ⟨j, hj, h | h⟩ <;> interval_cases j <;> simp only [rx0, rx1, (hp _).1] at h <;> tauto
  · rintro (h | h | h | h)
    · exact ⟨0, by omega, Or.inl h⟩
    · exact ⟨0, by omega, Or.inr h⟩
    · exact ⟨1, by omega, Or.inr (by simp only [rx1, (hp _).1]; exact h)⟩
    · exact ⟨1, by omega, Or.inl h⟩

theorem sc_iter {σ : Perm E} {u v : E} (h : σ.SameCycle u v) : ∃ i, v = (⇑σ)^[i] u := by
  obtain ⟨m, -, rfl⟩ := h.exists_nat_pow_eq
  exact ⟨m, by rw [Perm.iterate_eq_pow]⟩

section Basic
variable (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ) {w w' : E} (hw : Wd H ρ w) (hw' : Wd H ρ w')
  (hww : w ≠ w') (hX2 : H.f.SameCycle (H.e w) (H.e w'))
include hN h3 hw hw' hww hX2

theorem c_hW : H.f.SameCycle w w' := hw.symm.trans hw'

theorem c_hX : ∀ i j, i < 2 → j < 2 → (rx w (H.e w') i = rx w (H.e w') j ∨
    rx w (H.e w') i = H.e (rx w (H.e w') j)) → i = j :=
  r2_hX hN.plain hN.bridgeless (c_hW hN h3 hw hw' hww hX2) hww hX2
theorem c_hF : ∀ i j, i < 2 → j < 2 →
    H.f.SameCycle (rx w (H.e w') i) (rx w (H.e w') j) → i = j :=
  r2_hF hN.plain hN.bridgeless (c_hW hN h3 hw hw' hww hX2) hww hX2
theorem c_hR : ∀ i, i < 2 →
    H.f.SameCycle (H.e (rx w (H.e w') i)) (rx w (H.e w') ((i + 1) % 2)) :=
  r2_hR hN.plain hN.bridgeless (c_hW hN h3 hw hw' hww hX2) hww hX2

theorem c_x0 : Kr H w w' w := by
  have := side_x hN.plain (c_hX hN h3 hw hw' hww hX2) (c_hF hN h3 hw hw' hww hX2)
    (c_hR hN h3 hw hw' hww hX2) (i := 0) (by omega)
  simpa using this
theorem c_x1 : Kr H w w' (H.e w') := by
  have := side_x hN.plain (c_hX hN h3 hw hw' hww hX2) (c_hF hN h3 hw hw' hww hX2)
    (c_hR hN h3 hw hw' hww hX2) (i := 1) (by omega)
  simpa using this
theorem c_ex0 : ¬ Kr H w w' (H.e w) := by
  have := side_ex hN.plain le_rfl (c_hX hN h3 hw hw' hww hX2) (c_hF hN h3 hw hw' hww hX2)
    (c_hR hN h3 hw hw' hww hX2) hN.planar (i := 0) (by omega)
  simpa using this
theorem c_ex1 : ¬ Kr H w w' w' := by
  have := side_ex hN.plain le_rfl (c_hX hN h3 hw hw' hww hX2) (c_hF hN h3 hw hw' hww hX2)
    (c_hR hN h3 hw hw' hww hX2) hN.planar (i := 1) (by omega)
  simpa [(hN.plain w').1] using this

theorem c_ncl : H.NClosed (Kr H w w') := side_nclosed

theorem c_e {z : E} (hz : ¬ (z = w ∨ z = H.e w ∨ z = w' ∨ z = H.e w')) :
    Kr H w w' (H.e z) ↔ Kr H w w' z :=
  side_e hN.plain (c_hX hN h3 hw hw' hww hX2) (by rw [inX_r2 hN.plain]; exact hz)

theorem c_cut {z : E} (h1 : Kr H w w' z) (h2 : ¬ Kr H w w' (H.e z)) : z = w ∨ z = H.e w' := by
  by_contra h
  have hz : ¬ (z = w ∨ z = H.e w ∨ z = w' ∨ z = H.e w') := by
    rintro (h' | h' | h' | h')
    · exact h (Or.inl h')
    · exact c_ex0 hN h3 hw hw' hww hX2 (h' ▸ h1)
    · exact c_ex1 hN h3 hw hw' hww hX2 (h' ▸ h1)
    · exact h (Or.inr h')
  exact h2 ((c_e hN h3 hw hw' hww hX2 hz).2 h1)

theorem c_cut' {z : E} (h1 : ¬ Kr H w w' z) (h2 : Kr H w w' (H.e z)) : z = H.e w ∨ z = w' := by
  rcases c_cut hN h3 hw hw' hww hX2 h2 (by rwa [(hN.plain z).1]) with h | h
  · left; rw [← h, (hN.plain z).1]
  · right; have := congrArg H.e h; rwa [(hN.plain z).1, (hN.plain w').1] at this

theorem c_nsc {u v : E} (hu : H.n.SameCycle u v) : Kr H w w' u ↔ Kr H w w' v := by
  obtain ⟨m, -, rfl⟩ := hu.exists_nat_pow_eq
  clear hu
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Perm.mul_apply, c_ncl hN h3 hw hw' hww hX2]; exact ih

theorem not_W_rho : ¬ Wd H ρ ρ := fun h => not_face_n hN.bridgeless ρ h.symm
theorem not_W_erho : ¬ Wd H ρ (H.e ρ) := fun h => h3 (by
  have h1 := h.trans (face_e (H := H) ρ)
  have := hN.unpinched _ _ (sc_n_self ρ) (sc_ninv_self ρ) h1
  rw [this]; simp)

theorem rho_not_inX : ¬ (ρ = w ∨ ρ = H.e w ∨ ρ = w' ∨ ρ = H.e w') := by
  have a := not_W_rho hN h3 hw hw' hww hX2
  have b := not_W_erho hN h3 hw hw' hww hX2
  rintro (h | h | h | h)
  · exact a (h ▸ hw)
  · exact b (by have e1 : H.e ρ = w := by rw [h, (hN.plain w).1]
                rw [e1]; exact hw)
  · exact a (h ▸ hw')
  · exact b (by have e1 : H.e ρ = w' := by rw [h, (hN.plain w').1]
                rw [e1]; exact hw')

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
  rcases face_side hN.plain (c_hX hN h3 hw hw' hww hX2)
      (nonring (le_refl 2) (c_hR hN h3 hw hw' hww hX2) hz) with h | h
  · refine Or.inr (Or.inr (Or.inl fun v hv => ?_))
    obtain ⟨i, rfl⟩ := sc_iter hv; exact h i
  · refine Or.inr (Or.inr (Or.inr fun v hv => ?_))
    obtain ⟨i, rfl⟩ := sc_iter hv; exact h i

end Basic

section Far
variable (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ) {w w' : E} (hw : Wd H ρ w) (hw' : Wd H ρ w')
  (hww : w ≠ w') (hX2 : H.f.SameCycle (H.e w) (H.e w')) (hρK : Kr H w w' ρ)
include hN h3 hw hw' hww hX2

theorem c_outer_w : H.Outer (Kr H w w') w := fun h => c_ex0 hN h3 hw hw' hww hX2 h.2
theorem c_outer_ew : H.Outer (Kr H w w') (H.e w) := fun h => c_ex0 hN h3 hw hw' hww hX2 h.1
theorem c_outer_x1 : H.Outer (Kr H w w') (H.e w') := fun h =>
  c_ex1 hN h3 hw hw' hww hX2 (by simpa [(hN.plain w').1] using h.2)

open Classical in
/-- The far piece. -/
noncomputable abbrev HF (H : Map E) (w w' : E) : Map {z // H.Outer (Kr H w w') z} :=
  H.shrink (H.Outer (Kr H w w'))

def rtF : {z // H.Outer (Kr H w w') z} := ⟨w, c_outer_w hN h3 hw hw' hww hX2⟩

theorem f_kept_K {z : E} (hz : H.Outer (Kr H w w') z) (hK : Kr H w w' z) : z = w ∨ z = H.e w' :=
  c_cut hN h3 hw hw' hww hX2 hK (fun h => hz ⟨hK, h⟩)

theorem f_n_w (y : {z // H.Outer (Kr H w w') z}) (hy : y.1 = w) : ((HF H w w').n y).1 = H.e w' := by
  classical
  have := shrink_n_x hN.plain le_rfl (c_hX hN h3 hw hw' hww hX2) (c_hF hN h3 hw hw' hww hX2)
    (c_hR hN h3 hw hw' hww hX2) hN.planar (i := 1) (by omega) y (by simpa using hy)
  simpa using this

theorem f_n_x1 (y : {z // H.Outer (Kr H w w') z}) (hy : y.1 = H.e w') :
    ((HF H w w').n y).1 = w := by
  classical
  have := shrink_n_x hN.plain le_rfl (c_hX hN h3 hw hw' hww hX2) (c_hF hN h3 hw hw' hww hX2)
    (c_hR hN h3 hw hw' hww hX2) hN.planar (i := 0) (by omega) y (by simpa using hy)
  simpa using this

theorem f_hub (z : {z // H.Outer (Kr H w w') z}) :
    (HF H w w').n.SameCycle (rtF hN h3 hw hw' hww hX2) z ↔ z.1 = w ∨ z.1 = H.e w' := by
  constructor
  · intro h
    obtain ⟨m, -, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (f_n_w hN h3 hw hw' hww hX2 _ h)
      · exact Or.inl (f_n_x1 hN h3 hw hw' hww hX2 _ h)
  · rintro (h | h)
    · have : z = rtF hN h3 hw hw' hww hX2 := Subtype.ext h
      rw [this]
    · refine ⟨1, Subtype.ext ?_⟩
      simp only [zpow_one]
      rw [f_n_w hN h3 hw hw' hww hX2 _ rfl, h]

theorem inf_K (hρK : Kr H w w' ρ) {u : E} (hu : H.n.SameCycle ρ u) : Kr H w w' u :=
  (c_nsc hN h3 hw hw' hww hX2 hu).1 hρK

include hρK in
theorem f_cubic (z : {z // H.Outer (Kr H w w') z})
    (hz : ¬ (HF H w w').n.SameCycle (rtF hN h3 hw hw' hww hX2) z) :
    (HF H w w').n ((HF H w w').n ((HF H w w').n z)) = z := by
  classical
  rw [f_hub] at hz
  have hzK : ¬ Kr H w w' z.1 := fun h => hz (f_kept_K hN h3 hw hw' hww hX2 z.2 h)
  have hzi : ¬ H.n.SameCycle ρ z.1 := fun h => hzK (inf_K hN h3 hw hw' hww hX2 hρK h)
  have hc := hN.cubic _ hzi
  have hK : ∀ y, H.n.SameCycle z.1 y → H.Outer (Kr H w w') y := fun y hy h =>
    hzK ((c_nsc hN h3 hw hw' hww hX2 hy).2 h.1)
  have step : ∀ x : {z // H.Outer (Kr H w w') z}, H.n.SameCycle z.1 x.1 →
      ((HF H w w').n.symm x).1 = H.n.symm x.1 ∧
        H.n.SameCycle z.1 ((HF H w w').n.symm x).1 := by
    intro x hx
    have h1 := shrink_ninv_local hN.plain (outer_eclosed H hN.plain _) x
      (hK _ (hx.trans (sc_ninv_self _)))
    refine ⟨h1, ?_⟩
    rw [h1]; exact hx.trans (sc_ninv_self _)
  rw [cube_symm]
  apply Subtype.ext
  obtain ⟨a1, b1⟩ := step z (Perm.SameCycle.refl _ _)
  obtain ⟨a2, b2⟩ := step _ b1
  obtain ⟨a3, -⟩ := step _ b2
  rw [a3, a2, a1]
  exact (cube_symm H.n z.1).1 hc

include hρK in
theorem classN_F : ClassN (HF H w w') (rtF hN h3 hw hw' hww hX2) := by
  classical
  refine classN_shrink_base hN.plain (outer_eclosed H hN.plain _) hN.planar hN.bridgeless
    (f_cubic hN h3 hw hw' hww hX2 hρK) (fun z z' h1 h2 h => Subtype.ext ?_)
  rw [f_hub] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> rw [h1, h2] at h
  · exact (hN.bridgeless w (h.trans hX2.symm)).elim
  · exact (hN.bridgeless w (h.symm.trans hX2.symm)).elim

include hρK in
theorem rho_inner : H.Inner (Kr H w w') ρ :=
  ⟨hρK, (c_e hN h3 hw hw' hww hX2 (rho_not_inX hN h3 hw hw' hww hX2)).2 hρK⟩

end Far

section FR
variable {α : Type} (σ : Perm α) (P P' : α → Prop)

theorem fr_prepend (hPP : ∀ z, P' z → P z) {a y : α} (h1 : ¬ P' (σ a)) (h : IsFR σ P (σ a) y)
    (hy : P' y) : IsFR σ P' a y := by
  obtain ⟨j, hj, rfl, -, hmin⟩ := h
  refine ⟨j + 1, by omega, by rw [iterate_succ_apply], hy, fun i hi hij => ?_⟩
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · obtain rfl : i = 1 := by omega
    simpa using h1
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [iterate_succ_apply]
    exact fun h => hmin i' (by omega) (by omega) (hPP _ h)

theorem fr_append (hPP : ∀ z, P' z → P z) {a y : α} (h : IsFR σ P a y) (h1 : ¬ P' y)
    (h2 : P' (σ y)) : IsFR σ P' a (σ y) := by
  obtain ⟨j, hj, rfl, -, hmin⟩ := h
  refine ⟨j + 1, by omega, by rw [iterate_succ_apply'], h2, fun i hi hij => ?_⟩
  rcases Nat.lt_or_ge i j with h3 | h3
  · exact fun h => hmin i hi h3 (hPP _ h)
  · obtain rfl : i = j := by omega
    exact h1

end FR

/-- Kept darts of the near piece: the near side plus the far ends of ring edges, minus edge `w`. -/
def KN (H : Map E) (w w' : E) (z : E) : Prop :=
  (Kr H w w' z ∨ Kr H w w' (H.e z)) ∧ z ≠ w ∧ z ≠ H.e w

section Near
variable (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ) {w w' : E} (hw : Wd H ρ w) (hw' : Wd H ρ w')
  (hww : w ≠ w') (hX2 : H.f.SameCycle (H.e w) (H.e w')) (hρK : Kr H w w' ρ)
  (hconn : ∀ z, H.Conn ρ z)
include hN h3 hw hw' hww hX2

theorem kn_eclosed : H.EClosed (KN H w w') := by
  intro z; unfold KN
  have hp := hN.plain
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [(hp z).1] at h1; tauto, fun h => h3 (by rw [h]), fun h => h2 ?_⟩
    rw [h, (hp w).1]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by rw [(hp z).1]; tauto, fun h => h3 ?_, fun h => h2 ?_⟩
    · rw [← h, (hp z).1]
    · have := congrArg H.e h; rwa [(hp z).1, (hp w).1] at this

theorem kn_w' : KN H w w' w' :=
  ⟨Or.inr (c_x1 hN h3 hw hw' hww hX2), hww.symm,
    fun h => hN.bridgeless w (by rw [← h]; exact c_hW hN h3 hw hw' hww hX2)⟩

theorem kn_of_K {z : E} (hz : Kr H w w' z) (hzw : z ≠ w) : KN H w w' z :=
  ⟨Or.inl hz, hzw, fun h => c_ex0 hN h3 hw hw' hww hX2 (h ▸ hz)⟩

theorem kn_K {z : E} (hz : KN H w w' z) (hz' : z ≠ w') : Kr H w w' z := by
  by_contra h
  rcases hz.1 with h1 | h1
  · exact h h1
  · rcases c_cut' hN h3 hw hw' hww hX2 h h1 with h2 | h2
    · exact hz.2.2 h2
    · exact hz' h2

include hconn in
theorem outer_rev :
    H.Outer (ringSide H (rx w' (H.e w)) 2) = fun z => Kr H w w' z ∨ Kr H w w' (H.e z) := by
  have hc : ∀ z, H.Conn w z := fun z =>
    EqvGen.trans _ _ _ (EqvGen.symm _ _ (hconn w)) (hconn z)
  funext z
  apply propext
  unfold Map.Outer Map.Inner
  rw [side_rev hN.plain hN.bridgeless (c_hW hN h3 hw hw' hww hX2) hww hX2 hN.planar hc,
    side_rev hN.plain hN.bridgeless (c_hW hN h3 hw hw' hww hX2) hww hX2 hN.planar hc]
  tauto

include hconn in
theorem fr_w : IsFR H.f (fun z => Kr H w w' z ∨ Kr H w w' (H.e z)) w w' := by
  have hW := c_hW hN h3 hw hw' hww hX2
  have h := fr_ex hN.plain le_rfl (r2_hX hN.plain hN.bridgeless hW.symm hww.symm hX2.symm)
    (r2_hF hN.plain hN.bridgeless hW.symm hww.symm hX2.symm)
    (r2_hR hN.plain hN.bridgeless hW.symm hww.symm hX2.symm) hN.planar (i := 1) (by omega)
  simp only [rx1, (hN.plain w).1, show (1 + 1) % 2 = 0 from rfl, rx0] at h
  rw [outer_rev hN h3 hw hw' hww hX2 hconn] at h
  have h0 := isFR_frPerm H.f (fun z => Kr H w w' z ∨ Kr H w w' (H.e z)) (x := w)
    (Or.inl (c_x0 hN h3 hw hw' hww hX2))
  rwa [h] at h0

include hconn in
theorem fr_ew' : IsFR H.f (fun z => Kr H w w' z ∨ Kr H w w' (H.e z)) (H.e w') (H.e w) := by
  have hW := c_hW hN h3 hw hw' hww hX2
  have h := fr_ex hN.plain le_rfl (r2_hX hN.plain hN.bridgeless hW.symm hww.symm hX2.symm)
    (r2_hF hN.plain hN.bridgeless hW.symm hww.symm hX2.symm)
    (r2_hR hN.plain hN.bridgeless hW.symm hww.symm hX2.symm) hN.planar (i := 0) (by omega)
  simp only [rx0, show (0 + 1) % 2 = 1 from rfl, rx1] at h
  rw [outer_rev hN h3 hw hw' hww hX2 hconn] at h
  have h0 := isFR_frPerm H.f (fun z => Kr H w w' z ∨ Kr H w w' (H.e z)) (x := H.e w')
    (Or.inl (c_x1 hN h3 hw hw' hww hX2))
  rwa [h] at h0

end Near

section NearMap
variable (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ) {w w' : E} (hw : Wd H ρ w) (hw' : Wd H ρ w')
  (hww : w ≠ w') (hX2 : H.f.SameCycle (H.e w) (H.e w')) (hρK : Kr H w w' ρ)
  (hconn : ∀ z, H.Conn ρ z)
include hN h3 hw hw' hww hX2

open Classical in
/-- The near piece. -/
noncomputable abbrev HN (H : Map E) (w w' : E) : Map {z // KN H w w' z} := H.shrink (KN H w w')

/-- Renaming: the dart `w'` of the near piece plays the role of `w`. -/
def sgN (w w' : E) (z : {z // KN H w w' z}) : E := if z.1 = w' then w else z.1

theorem kn_nw : KN H w w' (H.n w) :=
  kn_of_K hN h3 hw hw' hww hX2 ((c_ncl hN h3 hw hw' hww hX2 w).2 (c_x0 hN h3 hw hw' hww hX2))
    (n_ne2 hN w)

include hconn in
theorem nN_nw : ((HN H w w').n.symm ⟨H.n w, kn_nw hN h3 hw hw' hww hX2⟩ : {z // KN H w w' z}).1
    = w' := by
  classical
  rw [shrink_nsymm hN.plain (kn_eclosed hN h3 hw hw' hww hX2)]
  refine frPerm_eq _ _ ((kn_eclosed hN h3 hw hw' hww hX2 _).2 (kn_nw hN h3 hw hw' hww hX2)) ?_
  refine fr_prepend H.f _ _ (fun z hz => hz.1) ?_ ?_ (kn_w' hN h3 hw hw' hww hX2)
  · rw [f_e_eq]; simp [KN]
  · rw [f_e_eq]; simpa using fr_w hN h3 hw hw' hww hX2 hconn

theorem kn_ninv_w : KN H w w' (H.n.symm w) :=
  kn_of_K hN h3 hw hw' hww hX2
    ((c_nsc hN h3 hw hw' hww hX2 (sc_ninv_self w)).1 (c_x0 hN h3 hw hw' hww hX2))
    (fun h => n_ne2 hN w (by conv_lhs => rw [← h]
                             simp))

include hconn in
theorem nN_w' : ((HN H w w').n.symm ⟨w', kn_w' hN h3 hw hw' hww hX2⟩ : {z // KN H w w' z}).1
    = H.n.symm w := by
  classical
  rw [shrink_nsymm hN.plain (kn_eclosed hN h3 hw hw' hww hX2)]
  have hs : KN H w w' (H.e w') := (kn_eclosed hN h3 hw hw' hww hX2 _).2 (kn_w' hN h3 hw hw' hww hX2)
  refine frPerm_eq _ _ hs ?_
  have := fr_append H.f _ (KN H w w') (fun z hz => hz.1) (fr_ew' hN h3 hw hw' hww hX2 hconn)
    (by simp [KN]) (by rw [f_e_eq]; exact kn_ninv_w hN h3 hw hw' hww hX2)
  rwa [f_e_eq] at this

theorem sgN_K (z : {z // KN H w w' z}) : Kr H w w' (sgN w w' z) := by
  unfold sgN; split_ifs with h
  · exact c_x0 hN h3 hw hw' hww hX2
  · exact kn_K hN h3 hw hw' hww hX2 z.2 h

theorem sgN_face (z : {z // KN H w w' z}) : H.f.SameCycle z.1 (sgN w w' z) := by
  unfold sgN; split_ifs with h
  · rw [h]; exact (c_hW hN h3 hw hw' hww hX2).symm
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
  c_ex1 hN h3 hw hw' hww hX2 (h ▸ hu)

include hconn in
theorem sgN_n (z : {z // KN H w w' z}) :
    sgN w w' ((HN H w w').n.symm z) = H.n.symm (sgN w w' z) := by
  classical
  by_cases h1 : z.1 = w'
  · have : z = ⟨w', kn_w' hN h3 hw hw' hww hX2⟩ := Subtype.ext h1
    subst this
    have hK1 : Kr H w w' (H.n.symm w) :=
      (c_nsc hN h3 hw hw' hww hX2 (sc_ninv_self w)).1 (c_x0 hN h3 hw hw' hww hX2)
    have hne := K_ne_w' hN h3 hw hw' hww hX2 hK1
    rw [sgN_of_ne hN h3 hw hw' hww hX2 (by rw [nN_w' hN h3 hw hw' hww hX2 hconn]; exact hne),
      nN_w' hN h3 hw hw' hww hX2 hconn]
    simp [sgN]
  have hK := kn_K hN h3 hw hw' hww hX2 z.2 h1
  by_cases h2 : z.1 = H.n w
  · have : z = ⟨H.n w, kn_nw hN h3 hw hw' hww hX2⟩ := Subtype.ext h2
    subst this
    rw [sgN_of_ne hN h3 hw hw' hww hX2 h1]
    unfold sgN; rw [ite_eq_left (nN_nw hN h3 hw hw' hww hX2 hconn)]; simp
  have hK' : Kr H w w' (H.n.symm z.1) := (c_nsc hN h3 hw hw' hww hX2 (sc_ninv_self _)).1 hK
  have hkn : KN H w w' (H.n.symm z.1) := kn_of_K hN h3 hw hw' hww hX2 hK'
    (fun h => h2 (by have := congrArg H.n h; simpa using this))
  have hl := shrink_ninv_local hN.plain (kn_eclosed hN h3 hw hw' hww hX2) z hkn
  rw [sgN_of_ne hN h3 hw hw' hww hX2 h1, sgN_of_ne hN h3 hw hw' hww hX2
    (by rw [hl]; exact K_ne_w' hN h3 hw hw' hww hX2 hK'), hl]

include hconn in
theorem sgN_pow (z : {z // KN H w w' z}) (m : ℕ) :
    sgN w w' (((HN H w w').n.symm ^ m) z) = (H.n.symm ^ m) (sgN w w' z) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Perm.mul_apply, sgN_n hN h3 hw hw' hww hX2 hconn, ih, pow_succ',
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
    exact (sgN_pow hN h3 hw hw' hww hX2 hconn z m).symm
  · intro h
    obtain ⟨m, hm⟩ := h.exists_nat_pow_eq
    refine ⟨m, ?_⟩
    rw [zpow_natCast]
    apply sgN_inj hN h3 hw hw' hww hX2
    rw [← hm]; exact sgN_pow hN h3 hw hw' hww hX2 hconn z m

def rtN (hρK : Kr H w w' ρ) : {z // KN H w w' z} :=
  ⟨ρ, kn_of_K hN h3 hw hw' hww hX2 hρK (fun h => rho_not_inX hN h3 hw hw' hww hX2 (Or.inl h))⟩

theorem sgN_rt : sgN w w' (rtN hN h3 hw hw' hww hX2 hρK) = ρ :=
  sgN_of_ne hN h3 hw hw' hww hX2 (K_ne_w' hN h3 hw hw' hww hX2 hρK)

include hconn in
theorem classN_N : ClassN (HN H w w') (rtN hN h3 hw hw' hww hX2 hρK) := by
  classical
  have hcub : ∀ z : {z // KN H w w' z}, ¬ (HN H w w').n.SameCycle (rtN hN h3 hw hw' hww hX2 hρK) z →
      (HN H w w').n ((HN H w w').n ((HN H w w').n z)) = z := by
    intro z hz
    rw [scN_iff hN h3 hw hw' hww hX2 hconn, sgN_rt] at hz
    have hc := (cube_symm _ _).1 (hN.cubic _ hz)
    rw [cube_symm]
    apply sgN_inj hN h3 hw hw' hww hX2
    rw [sgN_n hN h3 hw hw' hww hX2 hconn, sgN_n hN h3 hw hw' hww hX2 hconn,
      sgN_n hN h3 hw hw' hww hX2 hconn, hc]
  refine classN_shrink_base hN.plain (kn_eclosed hN h3 hw hw' hww hX2) hN.planar hN.bridgeless
    hcub (fun z z' h1 h2 h => sgN_inj hN h3 hw hw' hww hX2 ?_)
  rw [scN_iff hN h3 hw hw' hww hX2 hconn, sgN_rt] at h1 h2
  exact hN.unpinched _ _ h1 h2 (((sgN_face hN h3 hw hw' hww hX2 z).symm.trans h).trans
    (sgN_face hN h3 hw hw' hww hX2 z'))

end NearMap

section Adj
variable (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ) {w w' : E} (hw : Wd H ρ w) (hw' : Wd H ρ w')
  (hww : w ≠ w') (hX2 : H.f.SameCycle (H.e w) (H.e w'))
include hN h3 hw hw' hww hX2

theorem rf_of {u v : E} (huv : H.f.SameCycle u v) (hu : ¬ H.Inner (Kr H w w') u)
    (hv : ¬ H.Inner (Kc (Kr H w w')) v) : H.f.SameCycle w u ∨ H.f.SameCycle (H.e w) u := by
  rcases face_class hN h3 hw hw' hww hX2 u with h | h | h | h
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
  · exact (hN.bridgeless z (((hx.trans hxz).symm.trans hy).trans hyz)).elim
  · exact Or.inl ⟨hx, hy⟩
  · exact Or.inr ⟨hx, hy⟩
  · exact (hN.bridgeless z (((hx.trans hxz).symm.trans hy).trans hyz)).elim

theorem inner_K_not {z : E} (h : H.Inner (Kr H w w') z) : ¬ H.Inner (Kc (Kr H w w')) z :=
  fun h' => h'.1 h.1
theorem inner_Kc_not {z : E} (h : H.Inner (Kc (Kr H w w')) z) : ¬ H.Inner (Kr H w w') z :=
  fun h' => h.1 h'.1

theorem adjOK_F {V0 : Type} [DecidableEq V0] {Adj0 : V0 → V0 → Prop} {φ : E → V0}
    (hA : AdjOK Adj0 H φ) : AdjOK Adj0 (HF H w w') (fun z => φ z.1) := by
  classical
  refine adjOK_shrink hN.plain (outer_eclosed H hN.plain _) hA (fun x y hx hy z hxz hyz => ?_)
  by_cases hz : H.Outer (Kr H w w') z
  · exact ⟨z, hz, hxz, hyz⟩
  have hz' : H.Inner (Kr H w w') z := by unfold Map.Outer at hz; tauto
  have hez : H.Inner (Kr H w w') (H.e z) := by
    unfold Map.Inner at hz' ⊢; rw [(hN.plain z).1]; exact hz'.symm
  have rx := rf_of hN h3 hw hw' hww hX2 hxz hx (inner_K_not hN h3 hw hw' hww hX2 hz')
  have ry := rf_of hN h3 hw hw' hww hX2 hyz hy (inner_K_not hN h3 hw hw' hww hX2 hez)
  rcases edge_ring hN h3 hw hw' hww hX2 rx ry hxz hyz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨w, c_outer_w hN h3 hw hw' hww hX2, h1.symm, h2.symm⟩
  · refine ⟨H.e w, c_outer_ew hN h3 hw hw' hww hX2, h1.symm, ?_⟩
    rw [(hN.plain w).1]; exact h2.symm

theorem adjOK_N {V0 : Type} [DecidableEq V0] {Adj0 : V0 → V0 → Prop} {φ : E → V0}
    (hA : AdjOK Adj0 H φ) : AdjOK Adj0 (HN H w w') (fun z => φ z.1) := by
  classical
  have hW := c_hW hN h3 hw hw' hww hX2
  have kw' := kn_w' hN h3 hw hw' hww hX2
  have kew' : KN H w w' (H.e w') := (kn_eclosed hN h3 hw hw' hww hX2 _).2 kw'
  have notIc : ∀ {x}, KN H w w' x → ¬ H.Inner (Kc (Kr H w w')) x := fun hx h => by
    rcases hx.1 with h1 | h1
    · exact h.1 h1
    · exact h.2 h1
  refine adjOK_shrink hN.plain (kn_eclosed hN h3 hw hw' hww hX2) hA
    (fun x y hx hy z hxz hyz => ?_)
  by_cases hz : KN H w w' z
  · exact ⟨z, hz, hxz, hyz⟩
  have pick : (H.f.SameCycle w x ∧ H.f.SameCycle (H.e w) y) ∨
      (H.f.SameCycle (H.e w) x ∧ H.f.SameCycle w y) := by
    by_cases hzw : z = w
    · subst hzw; exact Or.inl ⟨hxz.symm, hyz.symm⟩
    by_cases hzew : z = H.e w
    · subst hzew; rw [(hN.plain w).1] at hyz; exact Or.inr ⟨hxz.symm, hyz.symm⟩
    have hI : H.Inner (Kc (Kr H w w')) z := by
      unfold KN at hz; unfold Map.Inner Kc; push Not at hz
      by_contra h; push Not at h
      by_cases h1 : Kr H w w' z
      · exact hzew (hz (Or.inl h1) hzw)
      · exact hzew (hz (Or.inr (h h1)) hzw)
    have hIe : H.Inner (Kc (Kr H w w')) (H.e z) := by
      unfold Map.Inner Kc at hI ⊢; rw [(hN.plain z).1]; exact hI.symm
    have rx := rf_of hN h3 hw hw' hww hX2 hxz.symm (inner_Kc_not hN h3 hw hw' hww hX2 hI)
      (notIc hx)
    have ry := rf_of hN h3 hw hw' hww hX2 hyz.symm (inner_Kc_not hN h3 hw hw' hww hX2 hIe)
      (notIc hy)
    exact edge_ring hN h3 hw hw' hww hX2 (rx.imp (·.trans hxz.symm) (·.trans hxz.symm))
      (ry.imp (·.trans hyz.symm) (·.trans hyz.symm)) hxz hyz
  rcases pick with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨w', kw', h1.symm.trans hW, h2.symm.trans hX2⟩
  · refine ⟨H.e w', kew', h1.symm.trans hX2, ?_⟩
    rw [(hN.plain w').1]; exact h2.symm.trans hW

end Adj

section Step
variable {V0 : Type} [DecidableEq V0] {Adj0 : V0 → V0 → Prop}

/-- **Case 1a**: a face shares two edges with `W`; cut along the 2-ring and glue by `Dec.chord`. -/
theorem cut2_step {N : ℕ} (ih : IHyp Adj0 N) {φ : E → V0} (hcard : Fintype.card E ≤ N)
    (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ) {w w' : E} (hw : Wd H ρ w) (hw' : Wd H ρ w')
    (hww : w ≠ w') (hX2 : H.f.SameCycle (H.e w) (H.e w')) (hρK : Kr H w w' ρ)
    (hconn : ∀ z, H.Conn ρ z) (hF : FaceLab H φ) (hA : AdjOK Adj0 H φ) : Goal Adj0 H ρ φ := by
  classical
  have hp := hN.plain
  have hW := c_hW hN h3 hw hw' hww hX2
  have hfc : ∀ {x y}, H.f.SameCycle x y → φ x = φ y := fun h => faceLab_eq hF h
  have kw' := kn_w' hN h3 hw hw' hww hX2
  have kew' : KN H w w' (H.e w') := (kn_eclosed hN h3 hw hw' hww hX2 _).2 kw'
  have notIc : ∀ {x}, KN H w w' x → ¬ H.Inner (Kc (Kr H w w')) x := fun hx h => by
    rcases hx.1 with h1 | h1
    · exact h.1 h1
    · exact h.2 h1
  have cF : Fintype.card {z // H.Outer (Kr H w w') z} < N :=
    lt_of_lt_of_le (Fintype.card_subtype_lt (x := ρ)
      (fun h => h (rho_inner hN h3 hw hw' hww hX2 hρK))) hcard
  have gF := ih (HF H w w') (rtF hN h3 hw hw' hww hX2) (fun z => φ z.1) cF
    (classN_F hN h3 hw hw' hww hX2 hρK) (faceLab_shrink hF) (adjOK_F hN h3 hw hw' hww hX2 hA)
  have cN : Fintype.card {z // KN H w w' z} < N :=
    lt_of_lt_of_le (Fintype.card_subtype_lt (x := w) (fun h => h.2.1 rfl)) hcard
  have gN := ih (HN H w w') (rtN hN h3 hw hw' hww hX2 hρK) (fun z => φ z.1) cN
    (classN_N hN h3 hw hw' hww hX2 hρK hconn) (faceLab_shrink hF)
    (adjOK_N hN h3 hw hw' hww hX2 hA)
  unfold Goal at gF gN ⊢
  have eF : (fun z : {z // H.Outer (Kr H w w') z} => φ z.1)
      ((HF H w w').e (rtF hN h3 hw hw' hww hX2)) = φ (H.e w) := by
    simp only [shrink_e_val hp (outer_eclosed H hp _)]; rfl
  have eN : (fun z : {z // KN H w w' z} => φ z.1)
      ((HN H w w').e (rtN hN h3 hw hw' hww hX2 hρK)) = φ (H.e ρ) := by
    simp only [shrink_e_val hp (kn_eclosed hN h3 hw hw' hww hX2)]; rfl
  rw [eF] at gF; rw [eN] at gN
  have hS : Finset.univ.image φ = Finset.univ.image (fun z : {z // KN H w w' z} => φ z.1) ∪
      Finset.univ.image (fun z : {z // H.Outer (Kr H w w') z} => φ z.1) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hz : Kr H w w' z
      · by_cases hzw : z = w
        · subst hzw; exact Or.inr ⟨⟨_, c_outer_w hN h3 hw hw' hww hX2⟩, rfl⟩
        · exact Or.inl ⟨⟨z, kn_of_K hN h3 hw hw' hww hX2 hz hzw⟩, rfl⟩
      · exact Or.inr ⟨⟨z, fun h => hz h.1⟩, rfl⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩) <;> exact ⟨_, rfl⟩
  have memL : ∀ v, v ∈ φ ρ :: φ (H.e ρ) :: outer H ρ φ → ∃ u, H.n.SameCycle ρ u ∧ φ u = v := by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨ρ, Perm.SameCycle.refl _ _, rfl⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, sc_ninv_self ρ, (hfc (face_e (H := H) ρ)).symm⟩
    · exact mem_outer.1 hv
  rw [hS]
  refine Dec.chord _ _ (φ ρ) (φ (H.e ρ)) (φ w) (φ (H.e w)) (outer H ρ φ) _ _ gN gF
    ((hA w (H.e w)).2 ⟨w, Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩)
    (Finset.mem_image.2 ⟨⟨w', kw'⟩, Finset.mem_univ _, (hfc hW).symm⟩)
    (Finset.mem_image.2 ⟨⟨_, kew'⟩, Finset.mem_univ _, (hfc hX2).symm⟩) ?_ ?_ ?_ ?_ ?_ ?_
  · -- hint
    intro z hz1 hz2
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz1
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hz2
    rcases face_class hN h3 hw hw' hww hX2 a.1 with h | h | h | h
    · exact Or.inl (hfc h).symm
    · exact Or.inr (hfc h).symm
    · exact absurd (h b.1 (hF.inj _ _ hb).symm) b.2
    · exact absurd (h a.1 (Perm.SameCycle.refl _ _)) (notIc a.2)
  · -- hno
    intro u hu v hv huv
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨t, h1, h2⟩ := (hA _ _).1 huv
    rcases face_class hN h3 hw hw' hww hX2 a.1 with h | h | h | h
    · exact Or.inl (Finset.mem_image.2 ⟨⟨w, c_outer_w hN h3 hw hw' hww hX2⟩, Finset.mem_univ _,
        hfc h⟩)
    · exact Or.inl (Finset.mem_image.2 ⟨⟨_, c_outer_ew hN h3 hw hw' hww hX2⟩, Finset.mem_univ _,
        hfc h⟩)
    · have ht := h t h1
      have hne : H.e t ≠ w := fun he => c_ex0 hN h3 hw hw' hww hX2 (by
        have := congrArg H.e he; rw [(hp t).1] at this; rw [← this]; exact ht.1)
      exact Or.inr (Finset.mem_image.2 ⟨⟨_, kn_of_K hN h3 hw hw' hww hX2 ht.2 hne⟩,
        Finset.mem_univ _, (hfc h2).symm⟩)
    · exact absurd (h a.1 (Perm.SameCycle.refl _ _)) (notIc a.2)
  · -- hC1
    intro z hz _ _
    obtain ⟨u, hu, rfl⟩ := mem_outer.1 hz
    rw [scN_iff hN h3 hw hw' hww hX2 hconn, sgN_rt] at hu
    exact mem_outer.2 ⟨_, hu, (hfc (sgN_face hN h3 hw hw' hww hX2 u)).symm⟩
  · -- hC2
    intro z hz h1 h2
    obtain ⟨u, hu, rfl⟩ := mem_outer.1 hz
    rcases (f_hub hN h3 hw hw' hww hX2 u).1 hu with h | h
    · exact absurd (by rw [h]) h1
    · exact absurd (by rw [h]; exact hfc hX2.symm) h2
  · -- hI1
    intro z hz hn hm
    apply hn
    obtain ⟨u, hu, rfl⟩ := memL z hm
    have hK := inf_K hN h3 hw hw' hww hX2 hρK hu
    refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_outer.2 ?_))
    by_cases huw : u = w
    · subst huw
      refine ⟨⟨w', kw'⟩, ?_, (hfc hW).symm⟩
      rw [scN_iff hN h3 hw hw' hww hX2 hconn, sgN_rt]
      simpa [sgN] using hu
    · refine ⟨⟨u, kn_of_K hN h3 hw hw' hww hX2 hK huw⟩, ?_, rfl⟩
      rw [scN_iff hN h3 hw hw' hww hX2 hconn, sgN_rt,
        sgN_of_ne hN h3 hw hw' hww hX2 (K_ne_w' hN h3 hw hw' hww hX2 hK)]
      exact hu
  · -- hI2
    intro z hz hn hm
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨u, hu, hφ⟩ := memL _ hm
    rcases face_class hN h3 hw hw' hww hX2 b.1 with h | h | h | h
    · exact hn (by rw [← hfc h]; exact List.mem_cons_self)
    · exact hn (by rw [← hfc h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    · exact b.2 (h b.1 (Perm.SameCycle.refl _ _))
    · exact (h u (hF.inj _ _ hφ).symm).1 (inf_K hN h3 hw hw' hww hX2 hρK hu)

end Step

end FCT.Thom

import Thomassen.Shrink

/-!
# Removing Thomassen's vertex: contract the boundary of the face `W = face (n ρ)`

`W` is the outer face next to `A = face ρ` at the root node. When `W` meets every other face at
most once (`NoRing2`) and its only outer neighbors are `A` and `Y = face (n² ρ)` (`NoChord`),
contracting every edge of `W` gives a smaller map in the class with the same root; its root node
is the old one with `n ρ, n² ρ` replaced by the darts `n⁻¹ w` (`w ∈ W`, `w ≠ n ρ`), one in each
face across `W`.
-/

namespace FCT.Thom

open Equiv Function FCT FCT.Map Zoo.Thomassen

variable {E : Type} [Fintype E] [DecidableEq E] {H : Map E} {ρ : E}

/-- `z` is a dart of `W`. -/
def Wd (H : Map E) (ρ : E) (z : E) : Prop := H.f.SameCycle (H.n ρ) z

/-- Kept darts: edges off `W`. -/
def KW (H : Map E) (ρ : E) (z : E) : Prop := ¬ Wd H ρ z ∧ ¬ Wd H ρ (H.e z)

/-- `W` meets every face at most once across its edges. -/
def NoRing2 (H : Map E) (ρ : E) : Prop :=
  ∀ w w', Wd H ρ w → Wd H ρ w' → H.f.SameCycle (H.e w) (H.e w') → w = w'

/-- The only outer faces across `W` are `A = face ρ` and `Y = face (n² ρ)`. -/
def NoChord (H : Map E) (ρ : E) : Prop :=
  ∀ w u, Wd H ρ w → H.n.SameCycle ρ u → H.f.SameCycle (H.e w) u →
    H.f.SameCycle ρ u ∨ H.f.SameCycle (H.n (H.n ρ)) u

theorem sc_n_self (z : E) : H.n.SameCycle z (H.n z) := ⟨1, by simp⟩
theorem sc_ninv_self (z : E) : H.n.SameCycle z (H.n.symm z) := ⟨-1, by simp⟩

theorem ninv_of_cubic {z : E} (hc : H.n (H.n (H.n z)) = z) : H.n.symm z = H.n (H.n z) := by
  rw [Equiv.symm_apply_eq]; exact hc.symm

theorem ninv2_of_cubic {z : E} (hc : H.n (H.n (H.n z)) = z) : H.n.symm (H.n.symm z) = H.n z := by
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]; exact hc.symm

theorem face_e (y : E) : H.f.SameCycle (H.e y) (H.n.symm y) := ⟨1, by simp [f_e_eq]⟩

section Facts
variable (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ)
include hN

theorem n_f_eq (x : E) : H.n (H.f x) = H.e x := by
  have := H.nfe (H.e x); rwa [(hN.plain x).1] at this

theorem e_not_W {w : E} (hw : Wd H ρ w) : ¬ Wd H ρ (H.e w) :=
  fun h => hN.bridgeless w (hw.symm.trans h)

theorem kw_eclosed : H.EClosed (KW H ρ) := by
  intro z; unfold KW; rw [(hN.plain z).1]; tauto

/-- A dart of `W` other than `n ρ` is not at the root node. -/
theorem w_not_inf {w : E} (hw : Wd H ρ w) (hw0 : w ≠ H.n ρ) : ¬ H.n.SameCycle ρ w :=
  fun h => hw0 (hN.unpinched w (H.n ρ) h (sc_n_self ρ) hw.symm)

theorem w_cubic {w : E} (hw : Wd H ρ w) (hw0 : w ≠ H.n ρ) : H.n (H.n (H.n w)) = w :=
  hN.cubic w (w_not_inf hN hw hw0)

theorem n_w (w : E) : H.n w = H.e (H.f.symm w) := by
  rw [← n_f_eq hN]; simp

theorem W_symm {w : E} (hw : Wd H ρ w) : Wd H ρ (H.f.symm w) := hw.trans ⟨-1, by simp⟩
theorem W_f {w : E} (hw : Wd H ρ w) : Wd H ρ (H.f w) := hw.trans ⟨1, by simp⟩

theorem w0_W : Wd H ρ (H.n ρ) := Perm.SameCycle.refl _ _

include h3 in
/-- The kept dart `n⁻¹ w` in the face across `w`. -/
theorem g_K {w : E} (hw : Wd H ρ w) : KW H ρ (H.n.symm w) := by
  by_cases hw0 : w = H.n ρ
  · subst hw0
    simp only [Equiv.symm_apply_apply]
    refine ⟨fun h => not_face_n hN.bridgeless ρ h.symm, fun h => ?_⟩
    have h1 := h.trans (face_e (H := H) ρ)
    have := hN.unpinched _ _ (sc_n_self ρ) (sc_ninv_self ρ) h1
    apply h3
    have h2 : H.n (H.n ρ) = H.n (H.n.symm ρ) := by rw [this]
    simpa using h2
  · have hc := w_cubic hN hw hw0
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := cubic_unpinched hN.bridgeless hc (Perm.SameCycle.refl _ w)
        (sc_ninv_self w) (hw.symm.trans h)
      have h2 : H.n w = w := by
        conv_lhs => rw [this]
        simp
      exact not_face_n hN.bridgeless w (by rw [h2])
    · have h1 := face_e (H := H) (H.n.symm w)
      rw [ninv2_of_cubic hc, n_w hN] at h1
      exact e_not_W hN (W_symm hN hw) (h.trans h1)

theorem W_n2 : H.n (H.n ρ) = H.e (H.f.symm (H.n ρ)) := n_w hN (H.n ρ)

theorem n2_not_K : ¬ KW H ρ (H.n (H.n ρ)) := by
  rw [W_n2 hN]; intro h; apply h.2; rw [(hN.plain _).1]; exact W_symm hN (w0_W hN)

theorem w_not_K {w : E} (hw : Wd H ρ w) : ¬ KW H ρ w := fun h => h.1 hw

include h3 in
theorem kw_inf {u : E} (hu : H.n.SameCycle ρ u) (h1 : u ≠ H.n ρ) (h2 : u ≠ H.n (H.n ρ)) :
    KW H ρ u := by
  refine ⟨fun h => h1 (hN.unpinched u (H.n ρ) hu (sc_n_self ρ) h.symm), fun h => ?_⟩
  have hu' : H.n.SameCycle ρ (H.n.symm u) := hu.trans (sc_ninv_self u)
  have := hN.unpinched _ _ hu' (sc_n_self ρ) (h.trans (face_e (H := H) u)).symm
  apply h2; rw [← this]; simp

include h3 in
theorem rho_K : KW H ρ ρ :=
  kw_inf hN h3 (Perm.SameCycle.refl _ _) (fun h => not_face_n hN.bridgeless ρ (by rw [← h]))
    (fun h => h3 h.symm)

end Facts

section Shrink
variable (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ)
include hN h3

open Classical in
/-- The contracted map. -/
noncomputable abbrev Hr (H : Map E) (ρ : E) : Map {z // KW H ρ z} := H.shrink (KW H ρ)

theorem sc_of_symm {α : Type} (σ : Perm α) {x y : α} (h : σ.symm x = y) : σ.SameCycle x y :=
  ⟨-1, by rw [← h]; rfl⟩

/-- The kept darts at the new root node. -/
def InT (H : Map E) (ρ : E) (z : E) : Prop :=
  KW H ρ z ∧ (H.n.SameCycle ρ z ∨ ∃ w, Wd H ρ w ∧ w ≠ H.n ρ ∧ z = H.n.symm w)

theorem ninv_g {w : E} (hw : Wd H ρ w) (hw0 : w ≠ H.n ρ) :
    (((Hr H ρ).n.symm ⟨H.n.symm w, g_K hN h3 hw⟩ : {z // KW H ρ z}) : E)
      = H.n.symm (H.f.symm w) := by
  classical
  have hc := w_cubic hN hw hw0
  have e1 : H.n.symm (H.n.symm w) = H.e (H.f.symm w) := by rw [ninv2_of_cubic hc, n_w hN]
  have e2 : H.f (H.e (H.f.symm w)) = H.n.symm (H.f.symm w) := f_e_eq H _
  rw [shrink_ninv_two hN.plain (kw_eclosed hN) _ (by
      show ¬ KW H ρ (H.n.symm (H.n.symm w))
      rw [e1]; intro h; apply h.2; rw [(hN.plain _).1]; exact W_symm hN hw)
    (by show KW H ρ (H.f (H.n.symm (H.n.symm w))); rw [e1, e2]; exact g_K hN h3 (W_symm hN hw))]
  show H.f (H.n.symm (H.n.symm w)) = _
  rw [e1, e2]

theorem sc_n2 : H.n.SameCycle ρ (H.n (H.n ρ)) := (sc_n_self ρ).trans (sc_n_self _)
theorem sc_n3 : H.n.SameCycle ρ (H.n (H.n (H.n ρ))) := (sc_n2 hN h3).trans (sc_n_self _)

theorem fw0_ne : H.f (H.n ρ) ≠ H.n ρ := by
  intro h
  have e1 := n_f_eq hN (H.n ρ); rw [h] at e1
  have hf : H.f.SameCycle (H.e (H.n ρ)) ρ := ⟨1, by simp [f_e_eq]⟩
  rw [← e1] at hf
  exact h3 (hN.unpinched _ _ (sc_n2 hN h3) (Perm.SameCycle.refl _ _) hf)

theorem n_ne_self (u : E) : H.n u ≠ u := fun h =>
  not_face_n hN.bridgeless u (by rw [h])

theorem n3_K : KW H ρ (H.n (H.n (H.n ρ))) := by
  refine kw_inf hN h3 (sc_n3 hN h3) (fun h => h3 ?_) (fun h => n_ne_self hN h3 _ h)
  have := congrArg H.n.symm h; simpa using this

/-- Step 2b: across the removed corner. -/
theorem ninv_n3 :
    (((Hr H ρ).n.symm ⟨H.n (H.n (H.n ρ)), n3_K hN h3⟩ : {z // KW H ρ z}) : E)
      = H.n.symm (H.f.symm (H.n ρ)) := by
  classical
  have e2 : H.f (H.n (H.n ρ)) = H.n.symm (H.f.symm (H.n ρ)) := by
    rw [W_n2 hN, f_e_eq]
  rw [shrink_ninv_two hN.plain (kw_eclosed hN) _ (by simpa using n2_not_K hN)
    (by show KW H ρ (H.f (H.n.symm (H.n (H.n (H.n ρ)))))
        simp only [Equiv.symm_apply_apply]; rw [e2]; exact g_K hN h3 (W_symm hN (w0_W hN)))]
  show H.f (H.n.symm (H.n (H.n (H.n ρ)))) = _
  simp only [Equiv.symm_apply_apply]; exact e2

/-- The new root. -/
def rt : {z // KW H ρ z} := ⟨ρ, rho_K hN h3⟩

theorem sc_back {x y : {z // KW H ρ z}} (h : ((Hr H ρ).n.symm x : {z // KW H ρ z}) = y)
    (hy : (Hr H ρ).n.SameCycle (rt hN h3) y) : (Hr H ρ).n.SameCycle (rt hN h3) x :=
  hy.trans (sc_of_symm hN h3 _ h).symm

/-- Step 3a: every `g w` reaches the root. -/
theorem reach_g {w : E} (hw : Wd H ρ w) :
    (Hr H ρ).n.SameCycle (rt hN h3) ⟨H.n.symm w, g_K hN h3 hw⟩ := by
  obtain ⟨k, -, rfl⟩ := hw.exists_nat_pow_eq
  induction k with
  | zero =>
    have : (⟨H.n.symm ((H.f ^ 0) (H.n ρ)), g_K hN h3 hw⟩ : {z // KW H ρ z}) = rt hN h3 :=
      Subtype.ext (by simp [rt])
    rw [this]
  | succ k ih =>
    have hk : Wd H ρ ((H.f ^ k) (H.n ρ)) := ⟨k, rfl⟩
    by_cases h0 : (H.f ^ (k+1)) (H.n ρ) = H.n ρ
    · have : (⟨H.n.symm ((H.f ^ (k+1)) (H.n ρ)), g_K hN h3 hw⟩ : {z // KW H ρ z}) = rt hN h3 :=
        Subtype.ext (by simp [rt, h0])
      rw [this]
    · refine sc_back hN h3 (Subtype.ext ?_) (ih hk)
      rw [ninv_g hN h3 hw h0]
      congr 1
      rw [pow_succ']; simp

theorem finv_w0_ne : H.f.symm (H.n ρ) ≠ H.n ρ := by
  intro h; apply fw0_ne hN h3; conv_lhs => rw [← h]
  simp

theorem n_inj_of {a b : E} (h : H.n.symm a = b) : a = H.n b := by rw [← h]; simp

/-- The two non-kept darts at the root node. -/
theorem inf_cases {u : E} (hu : H.n.SameCycle ρ u) (hK : ¬ KW H ρ u) :
    u = H.n ρ ∨ u = H.n (H.n ρ) := by
  by_contra h; push Not at h; exact hK (kw_inf hN h3 hu h.1 h.2)

theorem T_n3_pred : InT H ρ (H.n.symm (H.f.symm (H.n ρ))) :=
  ⟨g_K hN h3 (W_symm hN (w0_W hN)),
    Or.inr ⟨_, W_symm hN (w0_W hN), finv_w0_ne hN h3, rfl⟩⟩

/-- Step 3b: kept darts at the root node reach the root. -/
theorem reach_inf (j : ℕ) (hu : KW H ρ ((H.n ^ j) ρ)) :
    (Hr H ρ).n.SameCycle (rt hN h3) ⟨_, hu⟩ := by
  classical
  induction j with
  | zero =>
    have : (⟨(H.n ^ 0) ρ, hu⟩ : {z // KW H ρ z}) = rt hN h3 := Subtype.ext (by simp [rt])
    rw [this]
  | succ j ih =>
    have hs : H.n.symm ((H.n ^ (j+1)) ρ) = (H.n ^ j) ρ := by
      rw [Equiv.symm_apply_eq, pow_succ']; rfl
    by_cases hj : KW H ρ ((H.n ^ j) ρ)
    · refine sc_back hN h3 (Subtype.ext ?_) (ih hj)
      rw [shrink_ninv_local hN.plain (kw_eclosed hN) _ (by simpa [hs] using hj)]; exact hs
    · rcases inf_cases hN h3 ⟨j, by simp⟩ hj with h | h
      · exact absurd (by rw [← h, ← hs]; simp) (fun e : (H.n ^ (j+1)) ρ = H.n (H.n ρ) =>
          n2_not_K hN (e ▸ hu))
      · have e3 : (H.n ^ (j+1)) ρ = H.n (H.n (H.n ρ)) := by rw [← h, ← hs]; simp
        have : (⟨(H.n ^ (j+1)) ρ, hu⟩ : {z // KW H ρ z}) = ⟨_, n3_K hN h3⟩ := Subtype.ext e3
        rw [this]
        exact sc_back hN h3 (Subtype.ext (ninv_n3 hN h3)) (reach_g hN h3 (W_symm hN (w0_W hN)))

/-- Step 4: the darts at the new root node are closed under `n'⁻¹`. -/
theorem T_closed (z : {z // KW H ρ z}) (hz : InT H ρ z.1) :
    InT H ρ (((Hr H ρ).n.symm z : {z // KW H ρ z}) : E) := by
  classical
  obtain ⟨zv, zk⟩ := z
  rcases hz.2 with hi | ⟨w, hw, hw0, rfl⟩
  · by_cases hK : KW H ρ (H.n.symm zv)
    · rw [shrink_ninv_local hN.plain (kw_eclosed hN) _ hK]
      exact ⟨hK, Or.inl (hi.trans (sc_ninv_self _))⟩
    · rcases inf_cases hN h3 (hi.trans (sc_ninv_self _)) hK with h | h
      · exact absurd (n_inj_of hN h3 h) (fun e : zv = H.n (H.n ρ) => n2_not_K hN (e ▸ zk))
      · have e3 : zv = H.n (H.n (H.n ρ)) := n_inj_of hN h3 h
        subst e3
        rw [ninv_n3 hN h3]; exact T_n3_pred hN h3
  · rw [ninv_g hN h3 hw hw0]
    by_cases h0 : H.f.symm w = H.n ρ
    · rw [h0]; simp only [Equiv.symm_apply_apply]
      exact ⟨rho_K hN h3, Or.inl (Perm.SameCycle.refl _ _)⟩
    · exact ⟨g_K hN h3 (W_symm hN hw), Or.inr ⟨_, W_symm hN hw, h0, rfl⟩⟩

theorem sc_iff_T (z : {z // KW H ρ z}) :
    (Hr H ρ).n.SameCycle (rt hN h3) z ↔ InT H ρ z.1 := by
  constructor
  · intro h
    rw [← Perm.sameCycle_inv] at h
    obtain ⟨k, -, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => exact ⟨rho_K hN h3, Or.inl (by simp [rt]; exact Perm.SameCycle.refl _ _)⟩
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact T_closed hN h3 _ ih
  · obtain ⟨zv, zk⟩ := z
    rintro ⟨-, hi | ⟨w, hw, -, rfl⟩⟩
    · obtain ⟨j, -, rfl⟩ := hi.exists_nat_pow_eq
      exact reach_inf hN h3 j zk
    · exact reach_g hN h3 hw

theorem n_W_not_K {w : E} (hw : Wd H ρ w) : ¬ KW H ρ (H.n w) := by
  rw [n_w hN]; intro h; apply h.2; rw [(hN.plain _).1]; exact W_symm hN hw

/-- A kept dart at a node (off the root node) carrying a non-kept dart is some `g w`. -/
theorem node_bad (z y : E) (hz : KW H ρ z) (hzi : ¬ H.n.SameCycle ρ z)
    (hzy : H.n.SameCycle z y) (hy : ¬ KW H ρ y) : InT H ρ z := by
  obtain ⟨w, hw, hzw⟩ : ∃ w, Wd H ρ w ∧ H.n.SameCycle z w := by
    by_cases hW : Wd H ρ y
    · exact ⟨y, hW, hzy⟩
    · have hey : Wd H ρ (H.e y) := by unfold KW at hy; tauto
      refine ⟨H.f (H.e y), W_f hN hey, hzy.trans ?_⟩
      have e1 : H.n (H.f (H.e y)) = y := by rw [n_f_eq hN, (hN.plain y).1]
      have h := sc_n_self (H := H) (H.f (H.e y)); rw [e1] at h; exact h.symm
  have hw0 : w ≠ H.n ρ := fun h => hzi (by rw [h] at hzw; exact (sc_n_self ρ).trans hzw.symm)
  have hc := w_cubic hN hw hw0
  rcases node3 H.n hc hzw.symm with rfl | rfl | rfl
  · exact absurd hw hz.1
  · exact absurd hz (n_W_not_K hN h3 hw)
  · exact ⟨hz, Or.inr ⟨w, hw, hw0, (ninv_of_cubic hc).symm⟩⟩

/-- Step 5: cubic away from the new root node. -/
theorem cubic_away (z : {z // KW H ρ z}) (hz : ¬ (Hr H ρ).n.SameCycle (rt hN h3) z) :
    (Hr H ρ).n ((Hr H ρ).n ((Hr H ρ).n z)) = z := by
  classical
  rw [sc_iff_T] at hz
  have hzi : ¬ H.n.SameCycle ρ z.1 := fun h => hz ⟨z.2, Or.inl h⟩
  have hc := hN.cubic _ hzi
  have hK : ∀ y, H.n.SameCycle z.1 y → KW H ρ y := fun y hy =>
    by_contra (fun h => hz (node_bad hN h3 _ _ z.2 hzi hy h))
  have step : ∀ x : {z // KW H ρ z}, H.n.SameCycle z.1 x.1 →
      ((Hr H ρ).n.symm x).1 = H.n.symm x.1 ∧ H.n.SameCycle z.1 ((Hr H ρ).n.symm x).1 := by
    intro x hx
    have h1 := shrink_ninv_local hN.plain (kw_eclosed hN) x (hK _ (hx.trans (sc_ninv_self _)))
    refine ⟨h1, ?_⟩
    rw [h1]; exact hx.trans (sc_ninv_self _)
  rw [cube_symm]
  apply Subtype.ext
  obtain ⟨a1, b1⟩ := step z (Perm.SameCycle.refl _ _)
  obtain ⟨a2, b2⟩ := step _ b1
  obtain ⟨a3, -⟩ := step _ b2
  rw [a3, a2, a1]
  exact (cube_symm H.n z.1).1 hc

theorem g_face (w : E) : H.f.SameCycle (H.e w) (H.n.symm w) := face_e w

theorem unp_g_inf (hR : NoRing2 H ρ) (hC : NoChord H ρ) {w u : E} (hw : Wd H ρ w)
    (hw0 : w ≠ H.n ρ) (hu : H.n.SameCycle ρ u) (huK : KW H ρ u)
    (h : H.f.SameCycle (H.n.symm w) u) : False := by
  have hwu : H.f.SameCycle (H.e w) u := (g_face hN h3 w).trans h
  rcases hC w u hw hu hwu with h1 | h1
  · have e1 := hN.unpinched _ _ (Perm.SameCycle.refl _ _) hu h1
    subst e1
    have h2 : H.f.SameCycle (H.e w) (H.e (H.n ρ)) := by
      have := g_face hN h3 (H.n ρ); simp only [Equiv.symm_apply_apply] at this
      exact hwu.trans this.symm
    exact hw0 (hR _ _ hw (w0_W hN) h2)
  · have e1 := hN.unpinched _ _ (sc_n2 hN h3) hu h1
    exact n2_not_K hN (e1 ▸ huK)

/-- Step 6: the new root node is unpinched. -/
theorem T_unpinched (hR : NoRing2 H ρ) (hC : NoChord H ρ) {a b : E} (ha : InT H ρ a)
    (hb : InT H ρ b) (h : H.f.SameCycle a b) : a = b := by
  rcases ha with ⟨haK, hai | ⟨w, hw, hw0, rfl⟩⟩ <;> rcases hb with ⟨hbK, hbi | ⟨w', hw', hw0', rfl⟩⟩
  · exact hN.unpinched _ _ hai hbi h
  · exact (unp_g_inf hN h3 hR hC hw' hw0' hai haK h.symm).elim
  · exact (unp_g_inf hN h3 hR hC hw hw0 hbi hbK h).elim
  · have := hR _ _ hw hw' (((g_face hN h3 w).trans h).trans (g_face hN h3 w').symm)
    rw [this]

/-- Step 7: the contracted map is in the class. -/
theorem classN_Hr (hR : NoRing2 H ρ) (hC : NoChord H ρ) : ClassN (Hr H ρ) (rt hN h3) := by
  classical
  refine classN_shrink_base hN.plain (kw_eclosed hN) hN.planar hN.bridgeless
    (cubic_away hN h3) (fun z z' h1 h2 h => Subtype.ext ?_)
  exact T_unpinched hN h3 hR hC ((sc_iff_T hN h3 z).1 h1) ((sc_iff_T hN h3 z').1 h2) h

end Shrink

section Step
variable {V0 : Type} [DecidableEq V0] {Adj0 : V0 → V0 → Prop}

/-- **M2: Thomassen's vertex removal.** If `n² ρ ≠ ρ`, `W = face (n ρ)` meets every face at most
once and has no chord to the outside, the labelled map is in the class `Dec` given the induction
hypothesis (contract `W`'s boundary, then `Dec.remove`). -/
theorem remove_step {N : ℕ} (ih : IHyp Adj0 N) {φ : E → V0} (hcard : Fintype.card E ≤ N)
    (hN : ClassN H ρ) (h3 : H.n (H.n ρ) ≠ ρ) (hR : NoRing2 H ρ) (hC : NoChord H ρ)
    (hF : FaceLab H φ) (hA : AdjOK Adj0 H φ) : Goal Adj0 H ρ φ := by
  classical
  have hfc : ∀ {x y}, H.f.SameCycle x y → φ x = φ y := fun h => faceLab_eq hF h
  have hWK : ∀ {x z}, KW H ρ x → H.f.SameCycle x z → ¬ Wd H ρ z :=
    fun hx h hz => hx.1 (hz.trans h.symm)
  have hcardK : Fintype.card {z // KW H ρ z} < N :=
    lt_of_lt_of_le (Fintype.card_subtype_lt (x := H.n ρ) (w_not_K hN (w0_W hN))) hcard
  have hAK : AdjOK Adj0 (Hr H ρ) (fun z => φ z.1) :=
    adjOK_shrink hN.plain (kw_eclosed hN) hA (fun x y hx hy z hxz hyz =>
      ⟨z, ⟨hWK hx hxz, hWK hy hyz⟩, hxz, hyz⟩)
  have hG := ih (Hr H ρ) (rt hN h3) (fun z => φ z.1) hcardK (classN_Hr hN h3 hR hC)
    (faceLab_shrink hF) hAK
  unfold Goal at hG ⊢
  have heq : ((Hr H ρ).e (rt hN h3)).1 = H.e ρ := shrink_e_val hN.plain (kw_eclosed hN) _
  have hb : (fun z : {z // KW H ρ z} => φ z.1) ((Hr H ρ).e (rt hN h3)) = φ (H.e ρ) := by
    simp only [heq]
  rw [hb] at hG
  have hS : Finset.univ.image φ
      = insert (φ (H.n ρ)) (Finset.univ.image (fun z : {z // KW H ρ z} => φ z.1)) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hz : KW H ρ z
      · exact Or.inr ⟨⟨z, hz⟩, rfl⟩
      · by_cases hW : Wd H ρ z
        · exact Or.inl (hfc hW).symm
        · have hW' : Wd H ρ (H.e z) := by unfold KW at hz; tauto
          refine Or.inr ⟨⟨_, g_K hN h3 hW'⟩, ?_⟩
          have := face_e (H := H) (H.e z); rw [(hN.plain z).1] at this
          exact (hfc this).symm
    · rintro (rfl | ⟨z, rfl⟩)
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  -- labels at the old root node
  have memL : ∀ v, v ∈ φ ρ :: φ (H.e ρ) :: outer H ρ φ → ∃ u, H.n.SameCycle ρ u ∧ φ u = v := by
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨ρ, Perm.SameCycle.refl _ _, rfl⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact ⟨_, sc_ninv_self ρ, (hfc (face_e (H := H) ρ)).symm⟩
    · exact mem_outer.1 hv
  have inR : ∀ v, InT H ρ v → φ v ∈ φ ρ :: φ (H.e ρ) :: outer (Hr H ρ) (rt hN h3) (fun z => φ z.1) :=
    fun v hv => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (mem_outer.2 ⟨⟨v, hv.1⟩, (sc_iff_T hN h3 _).2 hv, rfl⟩))
  have hwS : φ (H.n ρ) ∉ Finset.univ.image (fun z : {z // KW H ρ z} => φ z.1) := by
    intro h
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 h
    exact z.2.1 (hF.inj _ _ hz).symm
  rw [hS]
  refine Dec.remove _ _ _ (φ (H.n ρ)) (φ (H.n (H.n ρ))) _ _ hG
    (mem_outer.2 ⟨_, sc_n_self ρ, rfl⟩) ?_ ?_ hwS ?_ ?_ ?_
  · exact fun h => not_face_n hN.bridgeless ρ (hF.inj _ _ h).symm
  · intro h
    have h1 := (hF.inj _ _ h).trans (face_e (H := H) ρ)
    have := hN.unpinched _ _ (sc_n_self ρ) (sc_ninv_self ρ) h1
    apply h3; rw [this]; simp
  · intro z hz hadj
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    by_cases hm : φ x.1 ∈ φ ρ :: φ (H.e ρ) :: outer H ρ φ
    · obtain ⟨u, hu, hφu⟩ := memL _ hm
      obtain ⟨t, ht, h2⟩ := (hA _ _).1 hadj
      have htu : H.f.SameCycle (H.e t) u := h2.symm.trans (hF.inj _ _ hφu).symm
      rcases hC t u ht hu htu with h4 | h4
      · exact Or.inl (hφu.symm.trans (hfc h4).symm)
      · exact Or.inr (Or.inl (hφu.symm.trans (hfc h4).symm))
    · exact Or.inr (Or.inr hm)
  · intro z hz
    obtain ⟨z', -, rfl⟩ := mem_outer.1 hz
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro z hz hnot
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨fun hm => hnot ?_, fun hadj => hnot ?_⟩
    · obtain ⟨u, hu, hφu⟩ := memL _ hm
      rw [← hφu]
      by_cases huK : KW H ρ u
      · exact inR u ⟨huK, Or.inl hu⟩
      · rcases inf_cases hN h3 hu huK with rfl | rfl
        · exact absurd (hφu ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x)) hwS
        · have e2 : H.f (H.n (H.n ρ)) = H.n.symm (H.f.symm (H.n ρ)) := by
            rw [W_n2 hN, f_e_eq]
          rw [← hF.const (H.n (H.n ρ)), e2]
          exact inR _ (T_n3_pred hN h3)
    · obtain ⟨t, ht, h2⟩ := (hA _ _).1 hadj
      show φ x.1 ∈ _
      rw [hfc (h2.trans (face_e (H := H) t))]
      by_cases h0 : t = H.n ρ
      · subst h0; simp only [Equiv.symm_apply_apply]; exact List.mem_cons_self
      · exact inR _ ⟨g_K hN h3 ht, Or.inr ⟨t, ht, h0, rfl⟩⟩

end Step

end FCT.Thom

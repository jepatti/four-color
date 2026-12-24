import Thomassen.Remove

/-!
# The degree-2 root node (`n² ρ = ρ`)

Both edges at the root node separate `A = face ρ` and `B = face (e ρ)`. Contract the edge of `ρ`:
the root node merges with the (cubic) far node, the new map is cubic, and its root `n ρ` sees
`B` then `A`; `Dec.swap` and `Dec.relax` give the goal.
-/

namespace FCT.Thom

open Equiv Function FCT FCT.Map Zoo.Thomassen

variable {E : Type} [Fintype E] [DecidableEq E] {H : Map E} {ρ : E}

/-- Kept darts: all but the edge of `ρ`. -/
def K2 (H : Map E) (ρ : E) (z : E) : Prop := z ≠ ρ ∧ z ≠ H.e ρ

theorem pow_mod2 (σ : Perm E) {z : E} (hc : σ (σ z) = z) (m : ℕ) :
    (σ ^ m) z = (σ ^ (m % 2)) z := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 2
    · rw [Nat.mod_eq_of_lt hm]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
      have h2 : (σ ^ 2) z = z := by rw [sq, Perm.mul_apply]; exact hc
      rw [pow_add, Perm.mul_apply, h2, ih k (by omega), show (k + 2) % 2 = k % 2 by omega]

theorem node2 (σ : Perm E) {z u : E} (hc : σ (σ z) = z) (h : σ.SameCycle z u) :
    u = z ∨ u = σ z := by
  obtain ⟨m, -, rfl⟩ := h.exists_nat_pow_eq
  rw [pow_mod2 σ hc]
  have : m % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases (m % 2) <;> simp

theorem n_ne2 (hN : ClassN H ρ) (u : E) : H.n u ≠ u := fun h =>
  not_face_n hN.bridgeless u (by rw [h])

section D2
variable (hN : ClassN H ρ) (h2 : H.n (H.n ρ) = ρ) (hne : H.n ρ ≠ H.e ρ)
include hN h2 hne

theorem k2_eclosed : H.EClosed (K2 H ρ) := by
  intro z; unfold K2
  constructor
  · rintro ⟨h1, h2⟩; refine ⟨fun h => h2 (by rw [h]), fun h => h1 ?_⟩
    rw [h, (hN.plain ρ).1]
  · rintro ⟨h1, h2⟩; refine ⟨fun h => h2 ?_, fun h => h1 ?_⟩
    · rw [← h, (hN.plain z).1]
    · have := congrArg H.e h; rwa [(hN.plain z).1, (hN.plain ρ).1] at this

theorem ninv_rho : H.n.symm ρ = H.n ρ := by rw [Equiv.symm_apply_eq]; exact h2.symm

theorem inf2 {u : E} (hu : H.n.SameCycle ρ u) : u = ρ ∨ u = H.n ρ := node2 H.n h2 hu

theorem e_not_inf : ¬ H.n.SameCycle ρ (H.e ρ) := by
  intro h
  rcases inf2 hN h2 hne h with h1 | h1
  · exact (hN.plain ρ).2 h1
  · exact hne h1.symm

theorem cub_e : H.n (H.n (H.n (H.e ρ))) = H.e ρ := hN.cubic _ (e_not_inf hN h2 hne)

theorem f_rho : H.f ρ = H.n (H.n (H.e ρ)) := by
  have : H.f (H.e (H.e ρ)) = H.n.symm (H.e ρ) := f_e_eq H _
  rw [(hN.plain ρ).1] at this; rw [this, ninv_of_cubic (cub_e hN h2 hne)]

theorem f_erho : H.f (H.e ρ) = H.n ρ := by rw [f_e_eq, ninv_rho hN h2 hne]

theorem node_e_not_rho {u : E} (hu : H.n.SameCycle (H.e ρ) u) : u ≠ ρ := by
  rintro rfl; exact e_not_inf hN h2 hne hu.symm

theorem k2_nrho : K2 H ρ (H.n ρ) := ⟨n_ne2 hN _, hne⟩
theorem k2_a1 : K2 H ρ (H.n (H.e ρ)) :=
  ⟨node_e_not_rho hN h2 hne (sc_n_self _), n_ne2 hN _⟩
theorem k2_a2 : K2 H ρ (H.n (H.n (H.e ρ))) := by
  refine ⟨node_e_not_rho hN h2 hne ((sc_n_self _).trans (sc_n_self _)), fun h => ?_⟩
  have := congrArg H.n h; rw [cub_e hN h2 hne] at this
  exact n_ne2 hN _ this.symm

open Classical in
noncomputable abbrev Hd (H : Map E) (ρ : E) : Map {z // K2 H ρ z} := H.shrink (K2 H ρ)

def rt2 : {z // K2 H ρ z} := ⟨H.n ρ, k2_nrho hN h2 hne⟩

theorem d2_cubic (z : {z // K2 H ρ z}) : (Hd H ρ).n ((Hd H ρ).n ((Hd H ρ).n z)) = z := by
  classical
  have hp := hN.plain; have hK := k2_eclosed hN h2 hne
  have a2K : K2 H ρ (H.f (H.n.symm (H.n ρ))) := by
    simp only [Equiv.symm_apply_apply, f_rho hN h2 hne]; exact k2_a2 hN h2 hne
  have nK : K2 H ρ (H.f (H.n.symm (H.n (H.e ρ)))) := by
    simp only [Equiv.symm_apply_apply, f_erho hN h2 hne]; exact k2_nrho hN h2 hne
  have s1 : ((Hd H ρ).n.symm ⟨H.n ρ, k2_nrho hN h2 hne⟩ : {z // K2 H ρ z})
      = ⟨_, k2_a2 hN h2 hne⟩ := by
    apply Subtype.ext
    rw [shrink_ninv_two hp hK _ (by simp [K2]) a2K]
    simp [f_rho hN h2 hne]
  have s2 : ((Hd H ρ).n.symm ⟨_, k2_a2 hN h2 hne⟩ : {z // K2 H ρ z})
      = ⟨_, k2_a1 hN h2 hne⟩ := by
    apply Subtype.ext
    rw [shrink_ninv_local hp hK _ (by simpa using k2_a1 hN h2 hne)]; simp
  have s3 : ((Hd H ρ).n.symm ⟨_, k2_a1 hN h2 hne⟩ : {z // K2 H ρ z})
      = ⟨_, k2_nrho hN h2 hne⟩ := by
    apply Subtype.ext
    rw [shrink_ninv_two hp hK _ (by simp [K2]) nK]
    simp [f_erho hN h2 hne]
  rw [cube_symm]
  by_cases hz0 : z.1 = H.n ρ
  · have : z = ⟨H.n ρ, k2_nrho hN h2 hne⟩ := Subtype.ext hz0
    rw [this, s1, s2, s3]
  by_cases hz1 : z.1 = H.n (H.e ρ)
  · have : z = ⟨_, k2_a1 hN h2 hne⟩ := Subtype.ext hz1
    rw [this, s3, s1, s2]
  by_cases hz2 : z.1 = H.n (H.n (H.e ρ))
  · have : z = ⟨_, k2_a2 hN h2 hne⟩ := Subtype.ext hz2
    rw [this, s2, s3, s1]
  -- an ordinary cubic node, untouched
  have hzi : ¬ H.n.SameCycle ρ z.1 := fun h => by
    rcases inf2 hN h2 hne h with h1 | h1
    · exact z.2.1 h1
    · exact hz0 h1
  have hc := hN.cubic _ hzi
  have hK2 : ∀ y, H.n.SameCycle z.1 y → K2 H ρ y := by
    intro y hy
    refine ⟨fun h => hzi (h ▸ hy).symm, fun h => ?_⟩
    rw [h] at hy
    rcases node3 H.n (cub_e hN h2 hne) hy.symm with h1 | h1 | h1
    · exact z.2.2 h1
    · exact hz1 h1
    · exact hz2 h1
  have step : ∀ x : {z // K2 H ρ z}, H.n.SameCycle z.1 x.1 →
      ((Hd H ρ).n.symm x).1 = H.n.symm x.1 ∧ H.n.SameCycle z.1 ((Hd H ρ).n.symm x).1 := by
    intro x hx
    have h1 := shrink_ninv_local hp hK x (hK2 _ (hx.trans (sc_ninv_self _)))
    refine ⟨h1, ?_⟩
    rw [h1]; exact hx.trans (sc_ninv_self _)
  apply Subtype.ext
  obtain ⟨a1, b1⟩ := step z (Perm.SameCycle.refl _ _)
  obtain ⟨a2, b2⟩ := step _ b1
  obtain ⟨a3, -⟩ := step _ b2
  rw [a3, a2, a1]
  exact (cube_symm H.n z.1).1 hc

theorem classN_Hd : ClassN (Hd H ρ) (rt2 hN h2 hne) := by
  classical
  have hp := hN.plain; have hK := k2_eclosed hN h2 hne
  have hb := bridgeless_shrink H hp hK hN.bridgeless
  exact ⟨plain_shrink H hp hK, planar_shrink H hp hK hN.planar, hb,
    fun z _ => d2_cubic hN h2 hne z,
    fun z z' h1 h2' h3' => cubic_unpinched hb (d2_cubic hN h2 hne _) h1 h2' h3'⟩

end D2

section D2Step
variable {V0 : Type} [DecidableEq V0] {Adj0 : V0 → V0 → Prop}

/-- **D2**: the degree-2 root node. -/
theorem d2_step {N : ℕ} (ih : IHyp Adj0 N) {φ : E → V0} (hcard : Fintype.card E ≤ N)
    (hN : ClassN H ρ) (h2 : H.n (H.n ρ) = ρ) (hne : H.n ρ ≠ H.e ρ)
    (hF : FaceLab H φ) (hA : AdjOK Adj0 H φ) : Goal Adj0 H ρ φ := by
  classical
  have hp := hN.plain; have hK := k2_eclosed hN h2 hne
  have hfc : ∀ {x y}, H.f.SameCycle x y → φ x = φ y := fun h => faceLab_eq hF h
  have hcardK : Fintype.card {z // K2 H ρ z} < N :=
    lt_of_lt_of_le (Fintype.card_subtype_lt (x := ρ) (fun h => h.1 rfl)) hcard
  have hen : H.e (H.n ρ) ≠ ρ := fun h => hne (by have := congrArg H.e h; rwa [(hp _).1] at this)
  have hen' : H.e (H.n ρ) ≠ H.e ρ := fun h => n_ne2 hN ρ (by
    have := congrArg H.e h; rwa [(hp _).1, (hp _).1] at this)
  have kA : K2 H ρ (H.e (H.n ρ)) := ⟨hen, hen'⟩
  have fA : H.f.SameCycle (H.e (H.n ρ)) ρ := by
    have := face_e (H := H) (H.n ρ); simpa using this
  have fB : H.f.SameCycle (H.e ρ) (H.n ρ) := by
    have := face_e (H := H) ρ; rwa [ninv_rho hN h2 hne] at this
  have hAK : AdjOK Adj0 (Hd H ρ) (fun z => φ z.1) := by
    refine adjOK_shrink hp hK hA (fun x y hx hy z hxz hyz => ?_)
    by_cases hz : K2 H ρ z
    · exact ⟨z, hz, hxz, hyz⟩
    · unfold K2 at hz; push Not at hz
      by_cases hzr : z = ρ
      · subst hzr
        refine ⟨_, kA, hxz.trans fA.symm, ?_⟩
        rw [(hp _).1]; exact hyz.trans fB
      · have hze := hz hzr; subst hze
        refine ⟨_, k2_nrho hN h2 hne, hxz.trans fB, ?_⟩
        rw [(hp ρ).1] at hyz; exact hyz.trans fA.symm
  have hG := ih (Hd H ρ) (rt2 hN h2 hne) (fun z => φ z.1) hcardK (classN_Hd hN h2 hne)
    (faceLab_shrink hF) hAK
  unfold Goal at hG ⊢
  have ha : (fun z : {z // K2 H ρ z} => φ z.1) (rt2 hN h2 hne) = φ (H.e ρ) := hfc fB.symm
  have hb : (fun z : {z // K2 H ρ z} => φ z.1) ((Hd H ρ).e (rt2 hN h2 hne)) = φ ρ := by
    simp only [shrink_e_val hp hK]; exact hfc fA
  rw [ha, hb] at hG
  have hS : Finset.univ.image (fun z : {z // K2 H ρ z} => φ z.1) = Finset.univ.image φ := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨z, rfl⟩
      by_cases hz : K2 H ρ z
      · exact ⟨⟨z, hz⟩, rfl⟩
      · unfold K2 at hz; push Not at hz
        by_cases hzr : z = ρ
        · subst hzr; exact ⟨⟨_, kA⟩, hfc fA⟩
        · rw [hz hzr]; exact ⟨⟨_, k2_nrho hN h2 hne⟩, hfc fB.symm⟩
  rw [hS] at hG
  refine Dec.relax _ _ _ _ _ (Dec.swap _ _ _ _ hG) ?_ ?_
  · intro z hz
    obtain ⟨u, hu, rfl⟩ := mem_outer.1 hz
    rcases inf2 hN h2 hne hu with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (by rw [hfc fB.symm]; exact List.mem_cons_self)
  · intro z hz
    obtain ⟨u, -, rfl⟩ := mem_outer.1 hz
    exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _))

end D2Step

end FCT.Thom

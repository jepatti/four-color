import Thomassen.Main

/-!
# Contracting edges (`shrink`) and the labelled data

General facts on `H.shrink K` (keep the darts of an `e`-closed `K`; the other edges are
contracted): faces are the old faces restricted to `K`, `n⁻¹` is the first return of `f` from
`e z`, and labels/adjacency transport.
-/

namespace FCT.Thom

open Equiv Function FCT FCT.Map Zoo.Thomassen

section FR
variable {α : Type} [Finite α] (σ : Perm α) (P : α → Prop)

theorem fr_two {x : α} (hx : P x) (h1 : ¬ P (σ x)) (h2 : P (σ (σ x))) :
    frPerm σ P x = σ (σ x) :=
  frPerm_eq σ P hx ⟨2, by omega, rfl, h2, fun i hi hi2 => by
    obtain rfl : i = 1 := by omega
    exact h1⟩

/-- Two points of `P` on one cycle of `σ` are on one cycle of the first return. -/
theorem fr_sameCycle {x y : α} (hx : P x) (hy : P y) (h : σ.SameCycle x y) :
    (frPerm σ P).SameCycle x y := by
  obtain ⟨k, -, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact Perm.SameCycle.refl _ _
    obtain ⟨j, hj, hjy, hPj, hmin⟩ := isFR_frPerm σ P hx
    have hjk : j ≤ k := by
      by_contra hlt
      exact hmin k hk (by omega) (by simpa [← Perm.iterate_eq_pow] using hy)
    have step : (frPerm σ P).SameCycle x (frPerm σ P x) := ⟨1, by simp⟩
    have e1 : (σ ^ k) x = (σ ^ (k - j)) (frPerm σ P x) := by
      rw [hjy, ← Perm.iterate_eq_pow, ← Perm.iterate_eq_pow, ← Function.iterate_add_apply]
      congr 1; omega
    rw [e1] at hy ⊢
    rcases Nat.lt_or_ge (k - j) k with hlt | hge
    · exact step.trans (ih (k - j) hlt (frPerm_mem_iff σ P x |>.2 hx) hy)
    · omega

end FR

variable {E : Type} [Fintype E] [DecidableEq E] {V0 : Type} [DecidableEq V0]
  {H : Map E} {K : E → Prop} [DecidablePred K]

theorem sc_shrink_f {x y : {z // K z}} :
    (H.shrink K).f.SameCycle x y ↔ H.f.SameCycle x.1 y.1 := by
  constructor
  · intro h; exact sameCycle_shrink_f h
  · intro h
    have h1 : (frPerm H.f K).SameCycle x.1 y.1 := fr_sameCycle H.f K x.2 y.2 h
    exact (Perm.sameCycle_subtypePerm (h := (H.ctr_invariant K).f)).2 h1

theorem shrink_ninv_local (hp : H.Plain) (hK : H.EClosed K) (w : {z // K z})
    (h : K (H.n.symm w.1)) : ((H.shrink K).n.symm w).1 = H.n.symm w.1 := by
  rw [shrink_nsymm hp hK, ← f_e_eq]
  exact frPerm_eq_of_mem H.f K ((hK _).2 w.2) (by rw [f_e_eq]; exact h)

theorem shrink_ninv_two (hp : H.Plain) (hK : H.EClosed K) (w : {z // K z})
    (h1 : ¬ K (H.n.symm w.1)) (h2 : K (H.f (H.n.symm w.1))) :
    ((H.shrink K).n.symm w).1 = H.f (H.n.symm w.1) := by
  rw [shrink_nsymm hp hK, ← f_e_eq]
  exact fr_two H.f K ((hK _).2 w.2) (by rw [f_e_eq]; exact h1) (by rw [f_e_eq]; exact h2)

theorem shrink_e_val (hp : H.Plain) (hK : H.EClosed K) (w : {z // K z}) :
    ((H.shrink K).e w).1 = H.e w.1 := shrink_e H hp hK w

theorem faceLab_shrink {φ : E → V0} (hF : FaceLab H φ) :
    FaceLab (H.shrink K) (fun z => φ z.1) := by
  refine ⟨fun z => ?_, fun x y h => sc_shrink_f.2 (hF.inj _ _ h)⟩
  show φ ((H.shrink K).f z).1 = φ z.1
  rw [shrink_f]
  exact (faceLab_eq hF (sameCycle_of_frPerm H.f K ⟨1, by simp⟩)).symm

/-- Adjacency transports if every adjacency between kept faces has a kept edge. -/
theorem adjOK_shrink {Adj0 : V0 → V0 → Prop} {φ : E → V0} (hp : H.Plain) (hK : H.EClosed K)
    (hA : AdjOK Adj0 H φ)
    (hkeep : ∀ x y : E, K x → K y → ∀ z, H.f.SameCycle x z → H.f.SameCycle y (H.e z) →
      ∃ z', K z' ∧ H.f.SameCycle x z' ∧ H.f.SameCycle y (H.e z')) :
    AdjOK Adj0 (H.shrink K) (fun z => φ z.1) := by
  intro x y
  refine (hA x.1 y.1).trans ⟨fun ⟨z, h1, h2⟩ => ?_, fun ⟨z, h1, h2⟩ => ?_⟩
  · obtain ⟨z', hz', h1', h2'⟩ := hkeep x.1 y.1 x.2 y.2 z h1 h2
    refine ⟨⟨z', hz'⟩, sc_shrink_f.2 h1', sc_shrink_f.2 ?_⟩
    rw [shrink_e_val hp hK]; exact h2'
  · refine ⟨z.1, sc_shrink_f.1 h1, ?_⟩
    have := sc_shrink_f.1 h2; rwa [shrink_e_val hp hK] at this

theorem image_shrink {φ : E → V0} :
    Finset.univ.image (fun z : {z // K z} => φ z.1) = (Finset.univ.filter K).image φ := by
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
  exact ⟨fun ⟨z, hz⟩ => ⟨z.1, z.2, hz⟩, fun ⟨z, hz, h⟩ => ⟨⟨z, hz⟩, h⟩⟩

theorem classN_shrink_base {ρ : {z // K z}} (hp : H.Plain) (hK : H.EClosed K) (hP : H.Planar)
    (hb : H.Bridgeless)
    (hcub : ∀ z, ¬ (H.shrink K).n.SameCycle ρ z →
      (H.shrink K).n ((H.shrink K).n ((H.shrink K).n z)) = z)
    (hun : ∀ z z', (H.shrink K).n.SameCycle ρ z → (H.shrink K).n.SameCycle ρ z' →
      H.f.SameCycle z.1 z'.1 → z = z') :
    ClassN (H.shrink K) ρ :=
  ⟨plain_shrink H hp hK, planar_shrink H hp hK hP, bridgeless_shrink H hp hK hb, hcub,
    fun z z' h1 h2 h3 => hun z z' h1 h2 (sc_shrink_f.1 h3)⟩

end FCT.Thom

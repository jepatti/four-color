module

public import FCT.Contract

@[expose] public section

/-!
# The dual map and merging faces

`dual M = ⟨e⁻¹, f⁻¹, n⁻¹⟩` swaps the roles of nodes and faces (and reverses orientation).
Contracting edges of the dual merges faces of `M`: `merge K = dual ((dual M).shrink K)` keeps the
darts of an `e`-closed set `K`, deletes the other edges, and merges the faces on their two sides.
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function Relation

universe u

section Period

variable {α : Type*} [Finite α] (σ : Perm α)

/-- A dart in the same cycle is an iterate below the period. -/
theorem exists_iter_lt {x y : α} (h : σ.SameCycle x y) :
    ∃ j < minimalPeriod σ x, (⇑σ)^[j] x = y := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  refine ⟨i % minimalPeriod σ x, Nat.mod_lt _ (periodic_pos σ x), ?_⟩
  rw [iterate_mod_minimalPeriod_eq, ← hi, Perm.coe_pow]

/-- **First return shortens cycles.** -/
theorem minimalPeriod_frPerm_le (P : α → Prop) {x : α} :
    minimalPeriod (frPerm σ P) x ≤ minimalPeriod σ x := by
  classical
  have : Fintype α := Fintype.ofFinite α
  set p := minimalPeriod (frPerm σ P) x
  set m := minimalPeriod σ x
  have hex : ∀ i : Fin p, ∃ j : Fin m, (⇑σ)^[j.1] x = (⇑(frPerm σ P))^[i.1] x := by
    intro i
    have h : (frPerm σ P).SameCycle x ((⇑(frPerm σ P))^[i.1] x) :=
      ⟨i.1, by rw [zpow_natCast, Perm.coe_pow]⟩
    obtain ⟨j, hj, hj'⟩ := exists_iter_lt σ (sameCycle_of_frPerm σ P h)
    exact ⟨⟨j, hj⟩, hj'⟩
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro a b hab
    have := (hg a).symm.trans ((congrArg (fun j : Fin m => (⇑σ)^[j.1] x) hab).trans (hg b))
    exact Fin.ext (iterate_injOn_Iio_minimalPeriod (f := frPerm σ P) (x := x)
      (show a.1 ∈ Set.Iio p from a.2) (show b.1 ∈ Set.Iio p from b.2) this)
  simpa using Fintype.card_le_of_injective g hinj

theorem minimalPeriod_perm_inv (x : α) : minimalPeriod (⇑σ⁻¹) x = minimalPeriod σ x := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
  unfold IsPeriodicPt IsFixedPt
  rw [← Perm.coe_pow, ← Perm.coe_pow, inv_pow, Perm.inv_eq_iff_eq, eq_comm]

theorem minimalPeriod_subtypePerm {P : α → Prop} (h : ∀ x, P (σ x) ↔ P x) (z : {x // P x}) :
    minimalPeriod (⇑(σ.subtypePerm h)) z = minimalPeriod σ z.1 := by
  refine minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
  unfold IsPeriodicPt IsFixedPt
  rw [← Perm.coe_pow, ← Perm.coe_pow, Perm.subtypePerm_pow, Subtype.ext_iff]
  rfl

end Period

namespace Map

variable {D : Type u} (M : Map D)

theorem enf (x : D) : M.e (M.n (M.f x)) = x := by
  have h1 : M.n * M.f * M.e = 1 := Perm.ext fun x => M.nfe x
  have h2 : M.e * M.n * M.f = 1 := by
    have : M.n * M.f = M.e⁻¹ := eq_inv_of_mul_eq_one_left h1
    rw [mul_assoc, this, mul_inv_cancel]
  exact congrArg (fun p : Perm D => p x) h2

/-- `f (e z) = n⁻¹ z`. -/
theorem f_e (z : D) : M.f (M.e z) = M.n⁻¹ z := by
  rw [Perm.eq_inv_iff_eq]; exact M.nfe z

/-- The dual map. -/
def dual : Map D :=
  ⟨M.e⁻¹, M.f⁻¹, M.n⁻¹, fun x => by
    show M.f⁻¹ (M.n⁻¹ (M.e⁻¹ x)) = x
    rw [Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq]
    exact (M.enf x).symm⟩

@[simp] theorem dual_e : M.dual.e = M.e⁻¹ := rfl
@[simp] theorem dual_n : M.dual.n = M.f⁻¹ := rfl
@[simp] theorem dual_f : M.dual.f = M.n⁻¹ := rfl

theorem orbits_inv (p : Perm D) : orbits p⁻¹ = orbits p := by
  unfold orbits
  have : Perm.SameCycle.setoid p⁻¹ = Perm.SameCycle.setoid p := by
    ext a b; exact Perm.sameCycle_inv
  rw [this]

theorem dual_components : M.dual.components = M.components := by
  unfold components
  have : (⟨EqvGen M.dual.Link, EqvGen.is_equivalence _⟩ : Setoid D) =
      ⟨EqvGen M.Link, EqvGen.is_equivalence _⟩ := by
    ext a b
    show EqvGen M.dual.Link a b ↔ EqvGen M.Link a b
    constructor
    · intro h
      induction h with
      | rel x y h =>
        rcases h with h | h | h
        · subst h; exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inl (by simp)))
        · subst h; exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr (Or.inr (by simp))))
        · subst h; exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr (Or.inl (by simp))))
      | refl => exact EqvGen.refl _
      | symm _ _ _ ih => exact EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
    · intro h
      induction h with
      | rel x y h =>
        rcases h with h | h | h
        · subst h; exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inl (by simp)))
        · subst h; exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr (Or.inr (by simp))))
        · subst h; exact EqvGen.symm _ _ (EqvGen.rel _ _ (Or.inr (Or.inl (by simp))))
      | refl => exact EqvGen.refl _
      | symm _ _ _ ih => exact EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  rw [this]

theorem planar_dual_iff : M.dual.Planar ↔ M.Planar := by
  unfold Planar
  rw [dual_components, dual_e, dual_n, dual_f, orbits_inv, orbits_inv, orbits_inv]
  constructor <;> intro h <;> omega

theorem dual_dual : M.dual.dual = M := by
  cases M; simp [dual]

variable [DecidableEq D] [Finite D]

/-- **Merge faces**: keep the darts of `K`, delete the other edges. -/
noncomputable def merge (K : D → Prop) : Map {z // K z} := (M.dual.shrink K).dual

theorem eclosed_dual {K : D → Prop} (hK : M.EClosed K) : M.dual.EClosed K := by
  intro z
  show K (M.e⁻¹ z) ↔ K z
  rw [← hK (M.e⁻¹ z)]; simp

theorem plain_dual (hp : M.Plain) : M.dual.Plain := by
  intro z
  have h1 : M.e⁻¹ z = M.e z := by rw [Perm.inv_eq_iff_eq, (hp z).1]
  refine ⟨?_, ?_⟩
  · show M.e⁻¹ (M.e⁻¹ z) = z
    rw [h1]; simp
  · show M.e⁻¹ z ≠ z
    rw [h1]; exact (hp z).2

theorem planar_merge (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) (hM : M.Planar) :
    (M.merge K).Planar := by
  unfold merge
  rw [planar_dual_iff]
  exact M.dual.planar_shrink (M.plain_dual hp) (M.eclosed_dual hK) ((M.planar_dual_iff).2 hM)

theorem plain_merge (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) : (M.merge K).Plain := by
  unfold merge
  exact (M.dual.shrink K).plain_dual (M.dual.plain_shrink (M.plain_dual hp) (M.eclosed_dual hK))

theorem merge_e (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) (z : {z // K z}) :
    ((M.merge K).e z).1 = M.e z.1 := by
  unfold merge
  show (((M.dual.shrink K).e)⁻¹ z).1 = M.e z.1
  have hpd := M.dual.plain_shrink (M.plain_dual hp) (M.eclosed_dual hK)
  have : ((M.dual.shrink K).e)⁻¹ z = (M.dual.shrink K).e z := by
    rw [Perm.inv_eq_iff_eq, (hpd z).1]
  rw [this, M.dual.shrink_e (M.plain_dual hp) (M.eclosed_dual hK)]
  show M.e⁻¹ z.1 = M.e z.1
  rw [Perm.inv_eq_iff_eq, (hp z.1).1]

/-- Faces of the merged map: cross the edge, then turn back round the node until a kept dart. -/
theorem merge_f (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) (z : {z // K z}) :
    ((M.merge K).f z).1 = frPerm M.n⁻¹ K (M.e z.1) := by
  have hz := z.2
  have hez : K (M.e⁻¹ z.1) := (M.eclosed_dual hK z.1).2 hz
  have h1 : M.e⁻¹ z.1 = M.e z.1 := by rw [Perm.inv_eq_iff_eq, (hp z.1).1]
  show ((((M.dual.ctr K).restrict (M.dual.ctr_invariant K)).n)⁻¹ z).1 = _
  have : (((M.dual.ctr K).restrict (M.dual.ctr_invariant K)).n)⁻¹ z =
      ⟨((M.dual.ctr K).n)⁻¹ z.1, by
        have := ((M.dual.ctr_invariant K).n (((M.dual.ctr K).n)⁻¹ z.1)); simp at this
        exact this.1 hz⟩ := by
    rw [Perm.inv_eq_iff_eq]; apply Subtype.ext; simp [restrict]
  rw [this]
  show ((frPerm M.dual.f K * frPerm M.dual.e K)⁻¹)⁻¹ z.1 = _
  rw [inv_inv, Perm.mul_apply, frPerm_eq_of_mem M.dual.e K hz hez]
  show frPerm M.n⁻¹ K (M.e⁻¹ z.1) = _
  rw [h1]


theorem precubic_merge {K : D → Prop} (hc : M.Precubic) :
    (M.merge K).Precubic := by
  intro z
  show minimalPeriod (⇑((M.dual.ctr K).restrict (M.dual.ctr_invariant K)).f⁻¹) z ≤ 3
  rw [minimalPeriod_perm_inv]
  rw [show ((M.dual.ctr K).restrict (M.dual.ctr_invariant K)).f =
    ((M.dual.ctr K).f).subtypePerm (M.dual.ctr_invariant K).f from rfl,
    minimalPeriod_subtypePerm (M.dual.ctr K).f]
  refine le_trans (minimalPeriod_frPerm_le _ K) ?_
  show minimalPeriod (⇑M.n⁻¹) z.1 ≤ 3
  rw [minimalPeriod_perm_inv]; exact hc z.1

omit [DecidableEq D] in
theorem card_merge_lt {K : D → Prop} {z : D} (hz : ¬ K z) :
    Nat.card {z // K z} < Nat.card D := by
  classical
  have : Fintype D := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt hz

end Map

end FCT

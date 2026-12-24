module

public import FCT.Adjacent
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Euler's formula as a charge count

`exists_pos`: in a planar plain cubic map without pinches, if the transfers `out` sum to at least
zero, some face is overcharged: `10 (6 - |F|) + Σ_{z ∈ F} out z > 0`.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function Finset

universe u

variable {D : Type u} [Fintype D] [DecidableEq D]

open scoped Classical in

theorem card_class (g : Perm D) (y : D) :
    (univ.filter (fun z => g.SameCycle y z)).card = minimalPeriod g y := by
  have h1 : minimalPeriod g y = minimalPeriod (g • ·) y := rfl
  have hs : MulAction.orbit (Subgroup.zpowers g) y = {z | g.SameCycle y z} := by
    ext z
    simp only [MulAction.mem_orbit_iff, Set.mem_ofPred_eq, Perm.SameCycle]
    constructor
    · rintro ⟨⟨_, ⟨i, rfl⟩⟩, hi⟩; exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩; exact ⟨⟨g ^ i, ⟨i, rfl⟩⟩, hi⟩
  rw [h1, MulAction.minimalPeriod_eq_card, ← Set.toFinset_card]
  congr 1
  simp only [hs, Set.toFinset_ofPred]

open scoped Classical in
theorem per_pos (g : Perm D) (y : D) : 0 < minimalPeriod g y := by
  rw [← card_class]; exact card_pos.2 ⟨y, by simp [Perm.SameCycle.refl]⟩

open scoped Classical in
/-- Faces counted by `Σ 1/|F|`. -/
theorem sum_inv_per (g : Perm D) :
    (∑ y, (1 : ℚ) / minimalPeriod g y) = (orbits g : ℚ) := by
  classical
  let Q := Quotient (Perm.SameCycle.setoid g)
  have hc : orbits g = Fintype.card Q := by
    unfold orbits; exact Nat.card_eq_fintype_card
  rw [hc, ← sum_fiberwise univ (fun y => (Quotient.mk _ y : Q))]
  rw [Fintype.card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h y =>
    have hfib : (univ.filter (fun z => (Quotient.mk _ z : Q) = Quotient.mk _ y)) =
        univ.filter (fun z => g.SameCycle y z) := by
      ext z; simp only [mem_filter, mem_univ, true_and, Quotient.eq]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [hfib]
    have : ∀ z ∈ univ.filter (fun z => g.SameCycle y z),
        (1 : ℚ) / minimalPeriod g z = 1 / minimalPeriod g y := by
      intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      rw [← card_class g z, ← card_class g y]
      congr 3; ext w; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => hz.trans h, fun h => hz.symm.trans h⟩
    rw [sum_congr rfl this, sum_const, card_class, nsmul_eq_mul]
    have := per_pos g y
    have : (minimalPeriod g y : ℚ) ≠ 0 := by positivity
    rw [mul_one_div_cancel this]; simp

theorem per_iter (g : Perm D) (y : D) (j : ℕ) : minimalPeriod g ((g^[j]) y) = minimalPeriod g y := by
  have hz : y ∈ periodicPts g := mk_mem_periodicPts (per_pos g y) (isPeriodicPt_minimalPeriod g y)
  exact minimalPeriod_apply_iterate hz j

theorem per_le (g : Perm D) (y : D) : minimalPeriod g y ≤ Fintype.card D := by
  rw [← card_class]; exact card_le_univ _

/-- Double counting round the cycles: `Σ_y (1/|F_y|) Σ_{j<|F_y|} h(g^j y) = Σ_y h y`. -/
theorem sum_cycle (g : Perm D) (h : D → ℚ) :
    (∑ y, (1 : ℚ) / minimalPeriod g y * ∑ j ∈ range (minimalPeriod g y), h ((g^[j]) y)) =
      ∑ y, h y := by
  set N := Fintype.card D + 1
  have e1 : ∀ y, (1 : ℚ) / minimalPeriod g y * ∑ j ∈ range (minimalPeriod g y), h ((g^[j]) y) =
      ∑ j ∈ range N, if j < minimalPeriod g y then h ((g^[j]) y) / minimalPeriod g y else 0 := by
    intro y
    have hle : minimalPeriod g y ≤ N := by have := per_le g y; omega
    rw [mul_sum, ← sum_range_add_sum_Ico _ hle]
    have : ∑ j ∈ Ico (minimalPeriod g y) N,
        (if j < minimalPeriod g y then h ((g^[j]) y) / minimalPeriod g y else 0) = 0 := by
      apply sum_eq_zero; intro j hj; simp only [mem_Ico] at hj
      have : ¬ j < minimalPeriod g y := by omega
      simp [this]
    rw [this, add_zero]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj; simp only [hj, ite_true]; ring
  simp_rw [e1]
  rw [sum_comm]
  have e2 : ∀ j ∈ range N, (∑ y, if j < minimalPeriod g y then h ((g^[j]) y) / minimalPeriod g y
      else 0) = ∑ y, if j < minimalPeriod g y then h y / minimalPeriod g y else 0 := by
    intro j _
    have hb : (fun y => (g ^ j) y) = (g ^ j : Perm D) := rfl
    rw [← Equiv.sum_comp (g ^ j)⁻¹]
    refine sum_congr rfl fun z _ => ?_
    have hz : (g^[j]) ((g ^ j)⁻¹ z) = z := by
      rw [← Perm.coe_pow]; simp
    have hp : minimalPeriod g ((g ^ j)⁻¹ z) = minimalPeriod g z := by
      conv_rhs => rw [← hz]
      rw [per_iter]
    rw [hz, hp]
  rw [sum_congr rfl e2, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have hle : minimalPeriod g y ≤ N := by have := per_le g y; omega
  rw [← sum_range_add_sum_Ico _ hle]
  have : ∑ j ∈ Ico (minimalPeriod g y) N,
      (if j < minimalPeriod g y then h y / minimalPeriod g y else 0) = 0 := by
    apply sum_eq_zero; intro j hj; simp only [mem_Ico] at hj
    have : ¬ j < minimalPeriod g y := by omega
    simp [this]
  rw [this, add_zero]
  have : ∀ j ∈ range (minimalPeriod g y),
      (if j < minimalPeriod g y then h y / minimalPeriod g y else 0) = h y / minimalPeriod g y := by
    intro j hj; simp only [mem_range] at hj; simp [hj]
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  have : (minimalPeriod g y : ℚ) ≠ 0 := by have := per_pos g y; positivity
  rw [mul_div_cancel₀ _ this]

theorem per_prime (g : Perm D) (y : D) {k : ℕ} (hk : k.Prime) (h : (g^[k]) y = y) (h1 : g y ≠ y) :
    minimalPeriod g y = k := by
  have hd : minimalPeriod g y ∣ k := IsPeriodicPt.minimalPeriod_dvd h
  rcases hk.eq_one_or_self_of_dvd _ hd with h' | h'
  · exact absurd (minimalPeriod_eq_one_iff_isFixedPt.1 h') h1
  · exact h'

theorem orbits_const (g : Perm D) {k : ℕ} (_hk : 0 < k) (h : ∀ y, minimalPeriod g y = k) :
    (orbits g : ℚ) = Fintype.card D / k := by
  rw [← sum_inv_per]; simp only [h, sum_const, card_univ, nsmul_eq_mul]; ring

theorem components_pos [Nonempty D] (G : Map D) : 0 < G.components := by
  unfold components
  have : Finite (Quotient (⟨Relation.EqvGen G.Link, Relation.EqvGen.is_equivalence _⟩ :
    Setoid D)) := Quotient.finite _
  have : Nonempty (Quotient (⟨Relation.EqvGen G.Link, Relation.EqvGen.is_equivalence _⟩ :
    Setoid D)) := ⟨Quotient.mk _ (Classical.arbitrary D)⟩
  exact Nat.card_pos

/-- The hub charge of the face through `y`: `10 (6 - |F|) + Σ_{z ∈ F} out z`. -/
noncomputable def hubCharge (G : Map D) (out : D → ℤ) (y : D) : ℤ :=
  10 * (6 - (minimalPeriod G.f y : ℤ)) + ∑ j ∈ range (minimalPeriod G.f y), out ((G.f^[j]) y)

/-- **Euler as a charge count.** -/
theorem exists_pos [Nonempty D] (G : Map D) (hP : G.Planar) (hp : G.Plain) (hc : G.Cubic)
    (hn : G.NoPinch) (out : D → ℤ) (hout : 0 ≤ ∑ y, out y) : ∃ y, 0 < hubCharge G out y := by
  by_contra hall
  push Not at hall
  have he : ∀ y, minimalPeriod G.e y = 2 :=
    fun y => per_prime G.e y Nat.prime_two (by simp [(hp y).1]) (hp y).2
  have hnn : ∀ y, minimalPeriod G.n y = 3 := by
    intro y
    refine per_prime G.n y Nat.prime_three (by simpa using hc y) ?_
    intro h; apply hn y; rw [h]
  have hE := orbits_const G.e (by norm_num) he
  have hN := orbits_const G.n (by norm_num) hnn
  have hPl : (Fintype.card D : ℚ) + 2 * G.components = orbits G.e + orbits G.n + orbits G.f := by
    have := hP; unfold Planar at this; rw [Nat.card_eq_fintype_card] at this; exact_mod_cast this
  have hcp : (1 : ℚ) ≤ G.components := by exact_mod_cast components_pos G
  -- Σ_y hubCharge y / |F_y| ≤ 0
  have hle : (∑ y, (hubCharge G out y : ℚ) / minimalPeriod G.f y) ≤ 0 := by
    apply sum_nonpos; intro y _
    have := per_pos G.f y
    exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hall y) (by positivity)
  have hsum : (∑ y, (hubCharge G out y : ℚ) / minimalPeriod G.f y) =
      60 * orbits G.f - 10 * Fintype.card D + ∑ y, (out y : ℚ) := by
    have h1 : ∀ y, (hubCharge G out y : ℚ) / minimalPeriod G.f y =
        60 * (1 / minimalPeriod G.f y) - 10 + (1 : ℚ) / minimalPeriod G.f y *
          ∑ j ∈ range (minimalPeriod G.f y), (out ((G.f^[j]) y) : ℚ) := by
      intro y
      have : (minimalPeriod G.f y : ℚ) ≠ 0 := by have := per_pos G.f y; positivity
      simp only [hubCharge]; push_cast
      field_simp
      ring
    simp_rw [h1]
    have hcy := sum_cycle G.f (fun z => (out z : ℚ))
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_inv_per, hcy]
    simp [mul_comm]
  rw [hsum] at hle
  have hout' : (0 : ℚ) ≤ ∑ y, (out y : ℚ) := by exact_mod_cast hout
  rw [hE, hN] at hPl
  nlinarith

end FCT.Map

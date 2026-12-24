module

public import FCT.Charge

@[expose] public section

/-!
# Discharging on any cubic map

Every face starts with charge `60 - 10 d`, where `d` is its number of sides, and charge moves across the edges. What one side of an
edge gives, the other side receives. By Euler's formula some face still ends with a positive charge (`exists_pos_charge`). There is
no list of rules here: any way of moving charge will do. The darts of the map need not be connected.
-/

namespace Light

open Equiv Function Finset FCT FCT.Map

variable {D : Type*} [Fintype D] [DecidableEq D] [Nonempty D] {G : Map D}

/-- what the theorems ask of a map: planar, two darts at each edge, three darts at each vertex -/
structure CubicMap (G : Map D) : Prop where
  planar : G.Planar
  plain : G.Plain
  cubic : G.Cubic
  ne : ∀ x, G.n x ≠ x

/-- the charge of the face of `x`, `k` times as large, when `t y` comes in across the edge of `y` -/
noncomputable def charge (G : Map D) (k : ℤ) (t : D → ℤ) (x : D) : ℤ :=
  k * (60 - 10 * (G.faceSize x : ℤ)) + ∑ i ∈ range (G.faceSize x), t (G.f^[i] x)

/-- **General discharging.** -/
theorem exists_pos_charge (hG : CubicMap G) {k : ℤ} (hk : 0 < k) (t : D → ℤ) (ht : ∀ x, t (G.e x) = - t x) :
    ∃ x, 0 < charge G k t x := by
  by_contra! h
  have ht0 : ∑ x, t x = 0 := by
    have h1 : ∑ x, t (G.e x) = ∑ x, t x := Equiv.sum_comp G.e t
    simp only [ht, sum_neg_distrib] at h1
    omega
  have hE := orbits_const G.e (k := 2) (by norm_num) fun y => per_prime G.e y Nat.prime_two (hG.plain y).1 (hG.plain y).2
  have hN := orbits_const G.n (k := 3) (by norm_num) fun y => per_prime G.n y Nat.prime_three (hG.cubic y) (hG.ne y)
  have hP : (Fintype.card D : ℚ) + 2 * G.components = orbits G.e + orbits G.n + orbits G.f := by
    have := hG.planar; unfold Planar at this; rw [Nat.card_eq_fintype_card] at this; exact_mod_cast this
  have hC : (1 : ℚ) ≤ G.components := by exact_mod_cast components_pos G
  have hle : ∑ x, (charge G k t x : ℚ) / minimalPeriod G.f x ≤ 0 :=
    sum_nonpos fun x _ => div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h x) (by positivity)
  have hsum : ∑ x, (charge G k t x : ℚ) / minimalPeriod G.f x = k * (60 * orbits G.f - 10 * Fintype.card D) + ∑ x, (t x : ℚ) := by
    have h1 : ∀ x, (charge G k t x : ℚ) / minimalPeriod G.f x = k * 60 * (1 / minimalPeriod G.f x) - k * 10 +
        (1 : ℚ) / minimalPeriod G.f x * ∑ i ∈ range (minimalPeriod G.f x), (t (G.f^[i] x) : ℚ) := by
      intro x
      have : (minimalPeriod G.f x : ℚ) ≠ 0 := by have := per_pos G.f x; positivity
      simp only [charge, faceSize]; push_cast
      field_simp
    simp_rw [h1]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_inv_per, sum_cycle G.f fun z => (t z : ℚ)]
    simp
    ring
  have ht0' : ∑ x, (t x : ℚ) = 0 := by exact_mod_cast ht0
  have hk' : (0 : ℚ) < k := by exact_mod_cast hk
  rw [hsum, ht0', add_zero, show (60 : ℚ) * orbits G.f - 10 * Fintype.card D = 120 * G.components by
    rw [hE, hN] at hP; linarith] at hle
  nlinarith

end Light

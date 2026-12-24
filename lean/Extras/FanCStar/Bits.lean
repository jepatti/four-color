module

public import FanCStar.Pack
public import Mathlib.Tactic.Common

@[expose] public section

/-!
# Soundness of the packed relation product

`rel R a b` is the pair `(a, b)` of the packed relation `R`.  Only one direction is needed: a pair
in a computed product comes from a pair in each factor (`prodJ_rel`).
-/

namespace FanCStar

open Traces

def rel (R a b : ℕ) : Prop := b < 64 ∧ R.testBit (64 * a + b) = true

theorem rel_zero (a b : ℕ) : ¬ rel 0 a b := by simp [rel]

theorem rel_or {R R' a b : ℕ} (h : rel (R ||| R') a b) : rel R a b ∨ rel R' a b := by
  obtain ⟨hb, h⟩ := h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl ⟨hb, h⟩
  · exact Or.inr ⟨hb, h⟩

theorem rel_sub {R R' a b : ℕ} (hs : subN R R' = true) (h : rel R a b) : rel R' a b := by
  refine ⟨h.1, ?_⟩
  have : R ||| R' = R' := by simpa [subN] using hs
  rw [← this, Nat.testBit_or, h.2, Bool.true_or]

/-- Multiplying a number whose bits sit at multiples of `64` by a number below `2 ^ 64`. -/
theorem mulBits (y : ℕ) (hy : y < 2 ^ 64) :
    ∀ x : ℕ, (∀ i, x.testBit i = true → i % 64 = 0) → ∀ p, (x * y).testBit p = true →
      x.testBit (64 * (p / 64)) = true ∧ y.testBit (p % 64) = true := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx p hp
    set r := x % 2 ^ 64 with hr
    set q := x / 2 ^ 64 with hq
    have hxq : x = 2 ^ 64 * q + r := (Nat.div_add_mod x (2 ^ 64)).symm
    have hr2 : r / 2 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      rw [Nat.testBit_div_two, hr, Nat.testBit_mod_two_pow]
      by_cases hi : i + 1 < 64
      · cases hxb : x.testBit (i + 1)
        · simp
        · have := hx _ hxb; omega
      · simp [hi]
    have hr1 : r ≤ 1 := by omega
    have hry : r * y < 2 ^ 64 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with h | h <;> simp only [h, zero_mul, one_mul] <;> [positivity; exact hy]
    have hmul : x * y = 2 ^ 64 * (q * y) + r * y := by rw [hxq]; ring
    rw [hmul, Nat.testBit_two_pow_mul_add _ hry] at hp
    by_cases hp64 : p < 64
    · simp only [hp64, ite_true] at hp
      have hr0 : r = 1 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with h | h
        · simp [h] at hp
        · exact h
      have hpd : p / 64 = 0 := by omega
      have hpm : p % 64 = p := by omega
      rw [hpd, hpm]
      refine ⟨?_, by simpa [hr0] using hp⟩
      have : (x % 2 ^ 64).testBit 0 = true := by rw [← hr, hr0]; decide
      rw [Nat.testBit_mod_two_pow] at this
      simpa using this
    · simp only [hp64, ite_false] at hp
      have hq0 : q ≠ 0 := by rintro h; simp [h] at hp
      have hqx : q < x := by
        have : 0 < x := by omega
        exact Nat.div_lt_self this (by norm_num)
      have hqb : ∀ i, q.testBit i = true → i % 64 = 0 := by
        intro i hi
        rw [hq, Nat.testBit_div_two_pow] at hi
        have := hx _ hi; omega
      obtain ⟨h1, h2⟩ := ih q hqx hqb (p - 64) hp
      rw [hq, Nat.testBit_div_two_pow] at h1
      refine ⟨?_, ?_⟩
      · have : 64 * ((p - 64) / 64) + 64 = 64 * (p / 64) := by omega
        rwa [this] at h1
      · have : (p - 64) % 64 = p % 64 := by omega
        rwa [this] at h2

theorem foldl_bits (k : ℕ) : ∀ (l : List ℕ) (acc p : ℕ),
    (l.foldl (fun a i => a ||| (1 <<< (k * i))) acc).testBit p = true →
      acc.testBit p = true ∨ ∃ i ∈ l, p = k * i
  | [], acc, p, h => Or.inl h
  | i :: l, acc, p, h => by
    rcases foldl_bits k l _ p h with h | ⟨j, hj, hp⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
        exact Or.inr ⟨i, by simp, by simpa [eq_comm] using h⟩
    · exact Or.inr ⟨j, by simp [hj], hp⟩

theorem MM_bits : ∀ i, MM.testBit i = true → i % 64 = 0 := by
  intro i hi
  rcases foldl_bits 64 _ 0 i hi with h | ⟨j, -, rfl⟩
  · simp at h
  · omega

theorem prodOne_rel {A B j a c : ℕ} (h : rel (prodOne A B j) a c) :
    j < 64 ∧ rel A a j ∧ rel B j c := by
  obtain ⟨hc, h⟩ := h
  unfold prodOne at h
  split_ifs at h with hj
  · rw [Nat.testBit_and, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hX : ∀ i, ((A >>> j) &&& MM).testBit i = true → i % 64 = 0 := by
      intro i hi; rw [Nat.testBit_and, Bool.and_eq_true] at hi; exact MM_bits i hi.2
    obtain ⟨h1, -⟩ := mulBits ONES (by unfold ONES; omega) _ hX _ h1
    have hY : (B >>> (64 * j)) &&& ONES < 2 ^ 64 :=
      lt_of_le_of_lt Nat.and_le_right (by unfold ONES; omega)
    rw [Nat.mul_comm] at h2
    obtain ⟨-, h2⟩ := mulBits _ hY MM MM_bits _ h2
    have hd : (64 * a + c) / 64 = a := by omega
    have hm : (64 * a + c) % 64 = c := by omega
    rw [hd, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at h1
    rw [hm, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at h2
    refine ⟨hj, ⟨hj, by rw [Nat.add_comm]; exact h1.1⟩, ⟨hc, h2.1⟩⟩
  · simp at h

theorem prodJ_rel {A B a c : ℕ} : ∀ {js : List ℕ}, rel (prodJ A B js) a c →
    ∃ j, rel A a j ∧ rel B j c
  | [], h => absurd h (rel_zero a c)
  | j :: js, h => by
    rcases rel_or h with h | h
    · obtain ⟨-, h1, h2⟩ := prodOne_rel h; exact ⟨j, h1, h2⟩
    · exact prodJ_rel h

theorem DIAG_bits : ∀ p, DIAG.testBit p = true → p = 65 * (p / 65) ∧ p / 65 < 57 := by
  intro p hp
  rcases foldl_bits 65 _ 0 p hp with h | ⟨j, hj, rfl⟩
  · simp at h
  · simp at hj; omega

/-- A relation meeting the diagonal has a fixed point. -/
theorem fix_of_diag {R : ℕ} (h : R &&& DIAG ≠ 0) : ∃ i, i < 57 ∧ rel R i i := by
  obtain ⟨p, hp⟩ := Nat.exists_testBit_of_ne_zero h
  rw [Nat.testBit_and, Bool.and_eq_true] at hp
  obtain ⟨h1, h2⟩ := DIAG_bits p hp.2
  refine ⟨p / 65, h2, by omega, ?_⟩
  have : 64 * (p / 65) + p / 65 = p := by omega
  rw [this]; exact hp.1

/-- The identity relation only relates a state to itself. -/
theorem rel_id {a b : ℕ} (h : rel idRel a b) : a = b ∧ a < 57 := by
  obtain ⟨hb, h⟩ := h
  obtain ⟨h1, h2⟩ := DIAG_bits _ h
  omega

end FanCStar

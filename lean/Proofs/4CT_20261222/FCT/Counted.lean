module

public import FCT.DredX
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

/-!
# Averages over Kempe switches

Take all colorings of the remainder, and for each of them all switches of its chains of color sum 1. A switch leaves the chains as they are,
and doing it twice undoes it. So the switched colorings run evenly over the colorings we started from (`average`), and a weight that is `≥ 0`
summed over the switches of any single coloring is `≥ 0` summed over all colorings. `Counted` states this for the ring vectors.
-/

namespace FCT.Dred

open Finset

/-- The unions of blocks of `B` -/
noncomputable def unions (k : ℕ) (B : ℕ → ℕ → Prop) : Finset (Fin k → Bool) := by
  classical exact univ.filter fun S => ∀ i j : Fin k, B i j → S i = S j

theorem mem_unions {k : ℕ} {B : ℕ → ℕ → Prop} {S : Fin k → Bool} : S ∈ unions k B ↔ ∀ i j : Fin k, B i j → S i = S j := by
  simp [unions]

/-- A set of positions below `k` as a set of numbers -/
def ext {k : ℕ} (S : Fin k → Bool) (i : ℕ) : Bool := if h : i < k then S ⟨i, h⟩ else false

theorem ext_lt {k : ℕ} (S : Fin k → Bool) {i : ℕ} (h : i < k) : ext S i = S ⟨i, h⟩ := dite_eq_left h

/-- The sum of `y` over all switches of `v` -/
noncomputable def switchSum (k : ℕ) (v : List ℕ) (B : ℕ → ℕ → Prop) (y : List ℕ → ℤ) : ℤ := ∑ S ∈ unions k B, y (flipL v 1 (ext S))

/-- The vectors of `Λ`, taken with suitable multiplicities, have the average property for chains of sum 1, and the multiplicities do not
change under permutations of the colors. -/
def Counted (k : ℕ) (Λ : List ℕ → Prop) : Prop :=
  ∃ W : Multiset (List ℕ), (∀ v, v ∈ W ↔ Λ v) ∧
    (∀ σ : ℕ → ℕ, (∀ x < 4, σ x < 4) → (∀ x < 4, ∀ y < 4, σ x = σ y → x = y) → W.map (List.map σ) = W) ∧
    ∀ y : List ℕ → ℤ, (∀ v, Λ v → ∀ B, Adm v 1 B →
      (∀ S : ℕ → Bool, (∀ i j, i < v.length → j < v.length → B i j → S i = S j) → Λ (flipL v 1 S)) → 0 ≤ switchSum k v B y) →
      0 ≤ (W.map y).sum

/-- The average argument, for any set `K` with switches `act`. -/
theorem average {α β : Type*} {K : Finset α} {I : α → Finset β} {act : α → β → α} (h1 : ∀ a ∈ K, ∀ b ∈ I a, act a b ∈ K)
    (h2 : ∀ a ∈ K, ∀ b ∈ I a, I (act a b) = I a) (h3 : ∀ a ∈ K, ∀ b ∈ I a, act (act a b) b = a) (h4 : ∀ a ∈ K, (I a).Nonempty)
    {y : α → ℤ} (hy : ∀ a ∈ K, 0 ≤ ∑ b ∈ I a, y (act a b)) : 0 ≤ ∑ a ∈ K, y a := by
  have key : (∑ a ∈ K, (y a : ℚ)) = ∑ a ∈ K, (∑ b ∈ I a, (y (act a b) : ℚ)) / #(I a) := by
    have e1 : ∀ a ∈ K, (y a : ℚ) = ∑ _b ∈ I a, (y a : ℚ) / #(I a) := by
      intro a ha
      have : (#(I a) : ℚ) ≠ 0 := by exact_mod_cast (card_pos.2 (h4 a ha)).ne'
      rw [sum_const, nsmul_eq_mul, mul_div_assoc', mul_div_cancel_left₀ _ this]
    rw [sum_congr rfl e1, sum_sigma', sum_congr rfl fun a _ => sum_div .., sum_sigma']
    refine sum_nbij' (fun x => ⟨act x.1 x.2, x.2⟩) (fun x => ⟨act x.1 x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
    all_goals
      rintro ⟨a, b⟩ h
      rw [mem_sigma] at h
      obtain ⟨ha, hb⟩ := h
    · exact mem_sigma.2 ⟨h1 a ha b hb, by rw [h2 a ha b hb]; exact hb⟩
    · exact mem_sigma.2 ⟨h1 a ha b hb, by rw [h2 a ha b hb]; exact hb⟩
    · simp [h3 a ha b hb]
    · simp [h3 a ha b hb]
    · simp only [h3 a ha b hb, h2 a ha b hb]
  have : (0 : ℚ) ≤ ∑ a ∈ K, (y a : ℚ) := by
    rw [key]
    exact sum_nonneg fun a ha => div_nonneg (by exact_mod_cast hy a ha) (Nat.cast_nonneg _)
  exact_mod_cast this

/-- What the ring vectors of the colorings of a remainder satisfy -/
structure RingSet (k : ℕ) (Λ : List ℕ → Prop) : Prop where
  kempe : KClosed Λ
  perm : FCT.Bulk.PermClosed Λ
  proper : ∀ v, Λ v → v.length = k ∧ (∀ d ∈ v, d < 4) ∧ properV k v = true
  counted : Counted k Λ

/-- **D-reducible**: no nonempty set of this kind avoids the good vectors. -/
def DRedX (C : Conf) : Prop := ∀ Λ : List ℕ → Prop, RingSet C.k Λ → (∀ v, Λ v → ¬ C.Good v) → ∀ v, ¬ Λ v

theorem dredX_of_dred (C : Conf) (hkF : C.k ≤ C.nF) (h : DRed C) : DRedX C := by
  obtain ⟨b0, hinit, hD⟩ := h
  intro Λ hR hng
  apply hD Λ hR.kempe (fun v hv => ⟨(hR.proper v hv).1, (hR.proper v hv).2.1⟩)
  intro v hv
  obtain ⟨h1, h4, hpr⟩ := hR.proper v hv
  have hx : enc v < 4 ^ C.k := h1 ▸ enc_lt4 v h4
  simp only [initChunk, List.all_eq_true, List.mem_range, Nat.zero_add] at hinit
  have := hinit _ hx
  rw [← h1, dec_enc _ h4, h1] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with (h | h) | h
  · rw [hpr] at h; exact absurd h (by simp)
  · exact h
  · exact absurd (C.goodV_sound h h4 (by rw [h1]; exact hkF)) (hng v hv)

end FCT.Dred

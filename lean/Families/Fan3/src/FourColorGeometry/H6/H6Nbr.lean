import FourColorGeometry.H6.H6Rows

/-! # Neighbourhood facts in H6(n), every hub degree `j + 9`

Names (`R = j + 11`): ring `0 .. j + 10`; run fives `k_s = R + s` (`s ≤ j + 1`, `u = k_(j+1)`);
`c1 = 2j + 13`; hub `2j + 14`; `c3 = 2j + 15`; tail `q0 .. q3 = 2j + 16 .. 2j + 19`.
`FEL6` is the edge predicate in linear form, so `omega` can use it. -/

namespace FourColor

open _root_.List

/-- The edges of H6, linear form. -/
def FEL6 (j u v : ℕ) : Prop :=
  (u, v) ∈ [(1, 0), (1, j + 11), (1, 2), (0, j + 10), (0, j + 12), (0, j + 11)] ∨
  (11 ≤ u ∧ u ≤ j + 10 ∧ (v + 1 = u ∨ u + v = 2 * j + 23 ∨ u + v = 2 * j + 22)) ∨
  (u, v) ∈ h6MidE j ∨
  ((j + 11 ≤ u ∧ u ≤ 2 * j + 11 ∧ v = 2 * j + 14) ∨ (u = j + 11 ∧ v = 2) ∨
    (j + 12 ≤ u ∧ u ≤ 2 * j + 11 ∧ v + 1 = u)) ∨
  (u, v) ∈ [(2, 2 * j + 14), (2, 3), (3, 2 * j + 14), (3, 4)] ∨
  (u, v) ∈ h6TailE (2 * j + 14) 4 5 6 7 8 9 (2 * j + 15) (2 * j + 16) (2 * j + 17) (2 * j + 18) (2 * j + 19)

theorem fep6_iff_lin {j u v : ℕ} : FEP6 j u v ↔ FEL6 j u v := by
  unfold FEP6 FEL6
  refine or_congr Iff.rfl (or_congr ?_ (or_congr Iff.rfl (or_congr ?_ Iff.rfl)))
  · constructor
    · rintro ⟨t, ht, h⟩
      simp only [mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at h
      omega
    · rintro ⟨h1, h2, h3⟩
      refine ⟨j + 10 - u, by omega, ?_⟩
      simp only [mem_cons, Prod.mk.injEq, not_mem_nil, or_false]
      omega
  · constructor
    · rintro ⟨s, hs, h | h⟩
      · simp only [Prod.mk.injEq] at h; omega
      · simp only [Prod.mk.injEq] at h; split_ifs at h <;> omega
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨u - (j + 11), by omega, Or.inl (by simp only [Prod.mk.injEq]; omega)⟩
      · exact ⟨0, by omega, Or.inr (by simp only [Prod.mk.injEq]; simp; omega)⟩
      · refine ⟨u - (j + 11), by omega, Or.inr ?_⟩
        simp only [Prod.mk.injEq]; split_ifs <;> omega

theorem adj6_lin {j x y : ℕ} : Adj6 j x y ↔ FEL6 j x y ∨ FEL6 j y x := by
  rw [adj6_iff, fep6_iff_lin, fep6_iff_lin]

macro "lin_unfold" "at" h:ident : tactic =>
  `(tactic| simp only [adj6_lin, FEL6, h6MidE, h6TailE, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at $h:ident)

/-- Prove `FEL6 j a b` for explicit names. -/
macro "lin" : tactic =>
  `(tactic| (simp only [FEL6, h6MidE, h6TailE, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, or_assoc, true_and, and_true, true_or, or_true] <;>
      (repeat' (first | (apply Or.inl; omega; done) | (apply Or.inr))) <;> omega))

/-- Prove `Adj6 j a b` for explicit names. -/
macro "adj" : tactic =>
  `(tactic| (apply adj6_lin.mpr; first | (apply Or.inl; lin; done) | (apply Or.inr; lin; done)))

/-! ### Characterisations -/

/-- The neighbours of the hub. -/
theorem hub_nbr6 {j x : ℕ} (h : Adj6 j x (2 * j + 14)) :
    x = 2 ∨ x = 3 ∨ x = 4 ∨ (j + 11 ≤ x ∧ x ≤ 2 * j + 17 ∧ x ≠ 2 * j + 14) := by
  lin_unfold at h; omega

theorem q0_nbr6 {j x : ℕ} (h : Adj6 j x (2 * j + 16)) :
    x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 2 * j + 14 ∨ x = 2 * j + 17 ∨ x = 2 * j + 19 := by
  lin_unfold at h; omega

theorem q3_nbr6 {j x : ℕ} (h : Adj6 j x (2 * j + 19)) :
    x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 2 * j + 16 ∨ x = 2 * j + 17 ∨ x = 2 * j + 18 := by
  lin_unfold at h; omega

theorem no_loop6 {j x : ℕ} (h : Adj6 j x x) : False := by
  lin_unfold at h; omega

/-- No face touches `q3`, `q1`, the hub and one more kernel face before the tail. -/
theorem no_common_tail6 {j x f : ℕ} (h1 : Adj6 j x (2 * j + 19)) (h2 : Adj6 j x (2 * j + 17))
    (h3 : Adj6 j x (2 * j + 14)) (hf : Adj6 j x f) (f1 : j + 11 ≤ f) (f2 : f ≤ 2 * j + 15)
    (f3 : f ≠ 2 * j + 14) : False := by
  have a := q3_nbr6 h1
  have b := hub_nbr6 h3
  have hx : x = 2 * j + 16 ∨ x = 2 * j + 17 := by omega
  rcases hx with rfl | rfl
  · have c := q0_nbr6 (adj6_symm hf); omega
  · exact no_loop6 h2

/-! ### Ring faces: a short kernel way to the hub -/

/-- Ring faces other than `2..8` touch a kernel face (not in the tail) that touches the hub. -/
theorem ring_foot6 (j p : ℕ) (hp : p < j + 11) (h : p ≤ 1 ∨ 9 ≤ p) :
    ∃ f, j + 11 ≤ f ∧ f ≤ 2 * j + 15 ∧ f ≠ 2 * j + 14 ∧ Adj6 j p f ∧ Adj6 j f (2 * j + 14) := by
  by_cases h1 : p ≤ 1
  · exact ⟨j + 11, by omega, by omega, by omega,
      by rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> adj, by adj⟩
  by_cases h9 : p = 9
  · subst h9; exact ⟨2 * j + 13, by omega, by omega, by omega, by adj, by adj⟩
  by_cases h10 : p = 10
  · subst h10; exact ⟨2 * j + 13, by omega, by omega, by omega, by adj, by adj⟩
  · exact ⟨2 * j + 22 - p, by omega, by omega, by omega, by adj, by adj⟩

/-- Every kernel face touches the hub or has a kernel neighbour that does. -/
theorem kernel_radius2_6 (j x : ℕ) (h1 : j + 11 ≤ x) (h2 : x < 2 * j + 20) :
    ∃ y, j + 11 ≤ y ∧ y < 2 * j + 20 ∧ Adj6 j x y ∧ Adj6 j y (2 * j + 14) := by
  by_cases a : x ≤ 2 * j + 11
  · by_cases b : x = 2 * j + 11
    · subst b; exact ⟨2 * j + 12, by omega, by omega, by adj, by adj⟩
    · exact ⟨x + 1, by omega, by omega, by adj, by adj⟩
  rcases (by omega : x = 2 * j + 12 ∨ x = 2 * j + 13 ∨ x = 2 * j + 14 ∨ x = 2 * j + 15 ∨
    x = 2 * j + 16 ∨ x = 2 * j + 17 ∨ x = 2 * j + 18 ∨ x = 2 * j + 19)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2 * j + 13, by omega, by omega, by adj, by adj⟩
  · exact ⟨2 * j + 12, by omega, by omega, by adj, by adj⟩
  · exact ⟨2 * j + 13, by omega, by omega, by adj, by adj⟩
  · exact ⟨2 * j + 13, by omega, by omega, by adj, by adj⟩
  · exact ⟨2 * j + 17, by omega, by omega, by adj, by adj⟩
  · exact ⟨2 * j + 16, by omega, by omega, by adj, by adj⟩
  · exact ⟨2 * j + 17, by omega, by omega, by adj, by adj⟩
  · exact ⟨2 * j + 17, by omega, by omega, by adj, by adj⟩

end FourColor

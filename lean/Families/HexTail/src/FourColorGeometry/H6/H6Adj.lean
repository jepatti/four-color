import FourColorGeometry.H6.H6Edges

/-! # Adjacency in H6(n) from its edge list, every hub degree `j + 9`

Names (`R = j + 11`): ring `0 .. j + 10`; run fives `k_s = R + s` (`s ≤ j + 1`); `c1 = 2j + 13`;
hub `2j + 14`; `c3 = 2j + 15`; tail `q0 .. q3 = 2j + 16 .. 2j + 19`. -/

namespace FourColor

open _root_.List

/-- Close a goal `e = (x, y)` from `h : e = (x', y')` by arithmetic. -/
macro "pe" : tactic => `(tactic| (try subst_vars; simp only [Prod.mk.injEq, Nat.add_one_ne_zero, ite_false, ite_true, ↓reduceIte, and_true, true_and] at *; first | omega | (split_ifs at * <;> omega)))

/-- Blocks in the steady state (second face `=` first `+ 1`, a kernel face `hd` already exposed). -/
theorem mem_blkE_steady (e : ℕ × ℕ) : ∀ i s L kn hd ks,
    e ∈ blkE i (s + L + i) (s + L + i + 1) (hd :: ks) s L kn ↔
      ∃ t, t < i ∧ (e = (s + L + i + 1 - t, s + L + i - t) ∨ e = (s + L + i + 1 - t, kn + t) ∨
        e = (s + L + i + 1 - t, if t = 0 then hd else kn + t - 1)) := by
  intro i
  induction i with
  | zero => intro s L kn hd ks; simp [blkE]
  | succ i ih =>
    intro s L kn hd ks
    have e0 : s + L + (i + 1) = s + L + i + 1 := rfl
    rw [e0, blkE, cons_append, headD_cons]
    simp only [mem_cons]
    rw [ih s L (kn + 1) kn (hd :: ks)]
    constructor
    · rintro (h | h | h | ⟨t, ht, h | h | h⟩)
      · exact ⟨0, by omega, Or.inl (by pe)⟩
      · exact ⟨0, by omega, Or.inr (Or.inl (by pe))⟩
      · exact ⟨0, by omega, Or.inr (Or.inr (by pe))⟩
      · exact ⟨t + 1, by omega, Or.inl (by pe)⟩
      · exact ⟨t + 1, by omega, Or.inr (Or.inl (by pe))⟩
      · exact ⟨t + 1, by omega, Or.inr (Or.inr (by pe))⟩
    · rintro ⟨t, ht, he⟩
      rcases t with _ | t
      · rcases he with h | h | h
        · exact Or.inl (by pe)
        · exact Or.inr (Or.inl (by pe))
        · exact Or.inr (Or.inr (Or.inl (by pe)))
      · refine Or.inr (Or.inr (Or.inr ⟨t, by omega, ?_⟩))
        rcases he with h | h | h
        · exact Or.inl (by pe)
        · exact Or.inr (Or.inl (by pe))
        · exact Or.inr (Or.inr (by pe))

/-- A run of `Y` steps over a descending run of names. -/
theorem mem_yE_run (e : ℕ × ℕ) (h a q x : ℕ) (rest : List ℕ) : ∀ m,
    e ∈ yE h (m + q) ((range' a m).reverse ++ x :: rest) ↔
      (∃ s, s < m ∧ (e = (a + s, h) ∨ e = (a + s, if s = 0 then x else a + s - 1))) ∨
        e ∈ yE h q (x :: rest) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : (range' a (m + 1)).reverse = (a + m) :: (range' a m).reverse := by
      rw [range'_concat]; simp
    obtain ⟨y, l, hl, hy⟩ : ∃ y l, (range' a m).reverse ++ x :: rest = y :: l ∧
        y = if m = 0 then x else a + m - 1 := by
      cases m with
      | zero => exact ⟨x, rest, rfl, rfl⟩
      | succ m =>
        refine ⟨a + m, (range' a m).reverse ++ x :: rest, ?_, by simp⟩
        rw [range'_concat]; simp
    rw [e1, cons_append, hl, show m + 1 + q = (m + q) + 1 by omega, yE, ← hl]
    simp only [mem_cons]
    rw [ih, hy]
    constructor
    · rintro (h1 | h1 | ⟨s, hs, h1⟩ | h1)
      · exact Or.inl ⟨m, by omega, Or.inl h1⟩
      · exact Or.inl ⟨m, by omega, Or.inr h1⟩
      · exact Or.inl ⟨s, by omega, h1⟩
      · exact Or.inr h1
    · rintro (⟨s, hs, h1⟩ | h1)
      · by_cases hsm : s = m
        · subst hsm
          rcases h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl ⟨s, by omega, h1⟩))
      · exact Or.inr (Or.inr (Or.inr h1))

/-- The edges of H6(j + 9), as a predicate on ordered pairs of names. -/
def FEP6 (j u v : ℕ) : Prop :=
  (u, v) ∈ [(1, 0), (1, j + 11), (1, 2), (0, j + 10), (0, j + 12), (0, j + 11)] ∨
  (∃ t, t < j ∧ (u, v) ∈ [(j + 10 - t, j + 9 - t), (j + 10 - t, j + 13 + t), (j + 10 - t, j + 12 + t)]) ∨
  (u, v) ∈ h6MidE j ∨
  (∃ s, s < j + 1 ∧ ((u, v) = (j + 11 + s, 2 * j + 14) ∨
    (u, v) = (j + 11 + s, if s = 0 then 2 else j + 11 + s - 1))) ∨
  (u, v) ∈ [(2, 2 * j + 14), (2, 3), (3, 2 * j + 14), (3, 4)] ∨
  (u, v) ∈ h6TailE (2 * j + 14) 4 5 6 7 8 9 (2 * j + 15) (2 * j + 16) (2 * j + 17) (2 * j + 18) (2 * j + 19)

theorem h6L_eq (j : ℕ) : h6L j = (range' (j + 11) (j + 1)).reverse ++ 2 :: [3, 4, 5, 6, 7, 8, 9, 2 * j + 15] := by
  have e : (range' (j + 11) (j + 1)).reverse = (2 * j + 11) :: (range' (j + 11) j).reverse := by
    rw [range'_concat]; simp; omega
  rw [e, h6L]; simp [range'_succ]

theorem blkE_h6 (j : ℕ) : blkE (j + 2) 0 1 [] 2 7 (j + 11) = (1, 0) :: (1, j + 11) :: (1, 2) ::
    (0, 2 + 7 + (j + 1)) :: (0, j + 11 + 1) :: (0, j + 11) ::
      blkE j (2 + 7 + j) (2 + 7 + j + 1) [j + 11 + 1, j + 11] 2 7 (j + 11 + 1 + 1) := rfl

theorem mem_h6E (j : ℕ) (e : ℕ × ℕ) : e ∈ h6E j ↔ FEP6 j e.1 e.2 := by
  obtain ⟨u, v⟩ := e
  have hy : yE (2 * j + 14) 2 [2, 3, 4, 5, 6, 7, 8, 9, 2 * j + 15] =
      [(2, 2 * j + 14), (2, 3), (3, 2 * j + 14), (3, 4)] := rfl
  rw [h6E, mem_append, mem_append, mem_append, blkE_h6, h6L_eq,
    show j + 3 = (j + 1) + 2 by omega, mem_yE_run, hy]
  simp only [mem_cons, mem_blkE_steady, FEP6, not_mem_nil, or_false]
  constructor
  · rintro ((h | h | h | h | h | h | ⟨t, ht, h | h | h⟩) | h | (⟨s, hs, h⟩ | h) | h)
    · left; left; exact h
    · left; right; left; exact h
    · left; right; right; left; exact h
    · left; right; right; right; left; pe
    · left; right; right; right; right; left; exact h
    · left; right; right; right; right; right; exact h
    · right; left; exact ⟨t, ht, Or.inl (by pe)⟩
    · right; left; exact ⟨t, ht, Or.inr (Or.inl (by pe))⟩
    · right; left; exact ⟨t, ht, Or.inr (Or.inr (by pe))⟩
    · right; right; left; exact h
    · right; right; right; left; exact ⟨s, hs, h⟩
    · right; right; right; right; left; exact h
    · right; right; right; right; right; exact h
  · rintro ((h | h | h | h | h | h) | ⟨t, ht, h | h | h⟩ | h | ⟨s, hs, h⟩ | h | h)
    · left; left; exact h
    · left; right; left; exact h
    · left; right; right; left; exact h
    · left; right; right; right; left; pe
    · left; right; right; right; right; left; exact h
    · left; right; right; right; right; right; left; exact h
    · left; right; right; right; right; right; right
      exact ⟨t, ht, Or.inl (by pe)⟩
    · left; right; right; right; right; right; right
      exact ⟨t, ht, Or.inr (Or.inl (by pe))⟩
    · left; right; right; right; right; right; right
      exact ⟨t, ht, Or.inr (Or.inr (by pe))⟩
    · right; left; exact h
    · right; right; left; left; exact ⟨s, hs, h⟩
    · right; right; left; right; exact h
    · right; right; right; exact h

/-- Adjacency of named faces. -/
def Adj6 (j x y : ℕ) : Prop := nbr (h6E j) (fun p => p == y) x = true

theorem adj6_iff {j x y : ℕ} : Adj6 j x y ↔ FEP6 j x y ∨ FEP6 j y x := by
  simp only [Adj6, nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left; rw [← h1, ← h2]; exact (mem_h6E j e).mp he
    · right; rw [← h1, ← h2]; exact (mem_h6E j e).mp he
  · rintro (h | h)
    · exact ⟨(x, y), (mem_h6E j _).mpr h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(y, x), (mem_h6E j _).mpr h, Or.inr ⟨rfl, rfl⟩⟩

theorem adj6_symm {j x y : ℕ} (h : Adj6 j x y) : Adj6 j y x := by
  rw [adj6_iff] at h ⊢; exact h.symm

end FourColor

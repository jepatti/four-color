import FourColorGeometry.F7.F7Edges

/-! # Adjacency in F7(n) from its edge list -/

namespace FourColor

open _root_.List

/-- The face exposed before block `t`. -/
def BZ (b0 kn t b : ℕ) : Prop := (t = 0 ∧ b = b0) ∨ (0 < t ∧ b + 1 = kn + t)

theorem mem_f7BE : ∀ (i b0 s kn a z : ℕ) (e : ℕ × ℕ), e ∈ f7BE i b0 s kn a z ↔
    (∃ t, t < i ∧ ∃ b, BZ b0 kn t b ∧
      e ∈ [(s + t, b), (s + t, kn + t), (s + t, s + t + 1), (b, z), (b, kn + t)]) ∨
    (∃ b, BZ b0 kn i b ∧ e ∈ f7TailE b (s + i) (kn + i) a z) := by
  intro i
  induction i with
  | zero =>
    intro b0 s kn a z e
    constructor
    · intro h; exact Or.inr ⟨b0, Or.inl ⟨rfl, rfl⟩, h⟩
    · rintro (⟨t, ht, -⟩ | ⟨b, hb, he⟩)
      · omega
      · rcases hb with ⟨-, rfl⟩ | ⟨h0, -⟩
        · exact he
        · omega
  | succ i ih =>
    intro b0 s kn a z e
    rw [f7BE]
    simp only [mem_cons]
    rw [ih]
    constructor
    · rintro (h | h | h | h | h | h)
      · exact Or.inl ⟨0, by omega, b0, Or.inl ⟨rfl, rfl⟩, by simp [h]⟩
      · exact Or.inl ⟨0, by omega, b0, Or.inl ⟨rfl, rfl⟩, by simp [h]⟩
      · exact Or.inl ⟨0, by omega, b0, Or.inl ⟨rfl, rfl⟩, by simp [h]⟩
      · exact Or.inl ⟨0, by omega, b0, Or.inl ⟨rfl, rfl⟩, by simp [h]⟩
      · exact Or.inl ⟨0, by omega, b0, Or.inl ⟨rfl, rfl⟩, by simp [h]⟩
      · rcases h with ⟨t, ht, b, hb, he⟩ | ⟨b, hb, he⟩
        · refine Or.inl ⟨t + 1, by omega, b, ?_, ?_⟩
          · unfold BZ at hb ⊢; omega
          · have e1 : s + 1 + t = s + (t + 1) := by omega
            have e2 : kn + 1 + t = kn + (t + 1) := by omega
            rw [e1, e2] at he; simpa only [mem_cons] using he
        · refine Or.inr ⟨b, ?_, ?_⟩
          · unfold BZ at hb ⊢; omega
          · have e1 : s + 1 + i = s + (i + 1) := by omega
            have e2 : kn + 1 + i = kn + (i + 1) := by omega
            rw [e1, e2] at he; exact he
    · rintro (⟨t, ht, b, hb, he⟩ | ⟨b, hb, he⟩)
      · rcases t with _ | t
        · have hb0 : b = b0 := by unfold BZ at hb; omega
          subst hb0
          simp only [mem_cons, not_mem_nil, or_false, Nat.add_zero] at he
          rcases he with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, by omega, b, ?_, ?_⟩)))))
          · unfold BZ at hb ⊢; omega
          · have e1 : s + 1 + t = s + (t + 1) := by omega
            have e2 : kn + 1 + t = kn + (t + 1) := by omega
            rw [e1, e2]; simpa only [mem_cons] using he
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, ?_, ?_⟩)))))
        · unfold BZ at hb ⊢; omega
        · have e1 : s + 1 + i = s + (i + 1) := by omega
          have e2 : kn + 1 + i = kn + (i + 1) := by omega
          rw [e1, e2]; exact he

/-- The edges of F7(j + 8), as a predicate on ordered pairs of names. -/
def FEP7 (j u v : ℕ) : Prop :=
  (u, v) ∈ [(1, 0), (1, j + 11), (1, 2), (2, j + 11), (2, j + 12), (2, 3), (j + 11, 0),
    (j + 11, j + 13), (j + 11, j + 12)] ∨
  (∃ t, t < j ∧ ∃ b, BZ (j + 12) (j + 14) t b ∧
    (u, v) ∈ [(3 + t, b), (3 + t, j + 14 + t), (3 + t, 3 + t + 1), (b, j + 13), (b, j + 14 + t)]) ∨
  (∃ b, BZ (j + 12) (j + 14) j b ∧ (u, v) ∈ f7TailE b (3 + j) (j + 14 + j) 0 (j + 13))

theorem mem_f7E (j : ℕ) (e : ℕ × ℕ) : e ∈ f7E j ↔ FEP7 j e.1 e.2 := by
  rw [f7E, mem_append, mem_f7BE, FEP7]

/-- Adjacency of named faces. -/
def Adj7 (j x y : ℕ) : Prop := nbr (f7E j) (fun p => p == y) x = true

theorem adj7_iff {j x y : ℕ} : Adj7 j x y ↔ FEP7 j x y ∨ FEP7 j y x := by
  simp only [Adj7, nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left; rw [← h1, ← h2]; exact (mem_f7E j e).mp he
    · right; rw [← h1, ← h2]; exact (mem_f7E j e).mp he
  · rintro (h | h)
    · exact ⟨(x, y), (mem_f7E j _).mpr h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(y, x), (mem_f7E j _).mpr h, Or.inr ⟨rfl, rfl⟩⟩

theorem adj7_symm {j x y : ℕ} (h : Adj7 j x y) : Adj7 j y x := by
  rw [adj7_iff] at h ⊢; exact h.symm

end FourColor

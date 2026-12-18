import FourColorGeometry.Franklin.FrProg

/-! # Face adjacency of Franklin's wheel in linear form, every `n = m + 5`

Names: ring `0 .. 2m+7` (`R = 2m+8`), kernel `kn m i = R + i`: sixes `i ≤ m+2`, fives `m+3, m+4`,
hub `m+5` (`= 3m+13`).  `FL m u v` is the edge predicate on ordered pairs, in a form `omega` reads. -/

namespace FourColor

open _root_.List

/-- `omega` after unfolding the kernel names. -/
macro "omg" : tactic => `(tactic| ((try simp only [kn] at *); omega))

theorem mem_frBlocksE (m : ℕ) (e : ℕ × ℕ) : ∀ i j, e ∈ frBlocksE m j i ↔ ∃ t, j ≤ t ∧ t < j + i ∧ e ∈ frBlkE m t
  | 0, j => by simp [frBlocksE]; intro t h1 h2; omega
  | i + 1, j => by
    rw [frBlocksE, mem_append, mem_frBlocksE m e i (j + 1)]
    constructor
    · rintro (h | ⟨t, h1, h2, h⟩)
      · exact ⟨j, le_refl _, by omega, h⟩
      · exact ⟨t, by omega, by omega, h⟩
    · rintro ⟨t, h1, h2, h⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact Or.inl h
      · exact Or.inr ⟨t, by omega, by omega, h⟩

theorem mem_frYchE (m : ℕ) (e : ℕ × ℕ) : ∀ j, e ∈ frYchE m j ↔
    (∃ s, 1 ≤ s ∧ s ≤ j ∧ (e = (kn m s, kn m (m + 5)) ∨ e = (kn m s, kn m (s - 1)))) ∨
      e = (kn m (m + 5), kn m 0)
  | 0 => by simp [frYchE]
  | j + 1 => by
    rw [frYchE, mem_cons, mem_cons, mem_frYchE m e j]
    constructor
    · rintro (h | h | (⟨s, h1, h2, h⟩ | h))
      · exact Or.inl ⟨j + 1, by omega, le_refl _, Or.inl h⟩
      · exact Or.inl ⟨j + 1, by omega, le_refl _, Or.inr (by simpa using h)⟩
      · exact Or.inl ⟨s, h1, by omega, h⟩
      · exact Or.inr h
    · rintro (⟨s, h1, h2, h⟩ | h)
      · rcases Nat.eq_or_lt_of_le h2 with rfl | h2
        · rcases h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (by simpa using h))
        · exact Or.inr (Or.inr (Or.inl ⟨s, h1, by omega, h⟩))
      · exact Or.inr (Or.inr (Or.inr h))

/-- The edges of Franklin's wheel, linear form. -/
def FL (m u v : ℕ) : Prop :=
  (u, v) ∈ frHeadE m ∨
  ((5 ≤ u ∧ u ≤ 2 * m + 5 ∧ u % 2 = 1 ∧ (v + 1 = u ∨ v = u + 1 ∨ 2 * v + u = 6 * m + 25)) ∨
   (6 ≤ u ∧ u ≤ 2 * m + 6 ∧ u % 2 = 0 ∧ (2 * v + u = 6 * m + 26 ∨ 2 * v + u = 6 * m + 24))) ∨
  (u, v) ∈ [(4, 3), (4, kn m (m + 3)), (4, kn m (m + 2)), (3, 2), (3, kn m (m + 4)), (3, kn m (m + 3)),
   (2, kn m 0), (2, kn m (m + 4)), (kn m (m + 4), kn m 0), (kn m (m + 4), kn m (m + 5)),
   (kn m (m + 4), kn m (m + 3))] ∨
  (kn m 1 ≤ u ∧ u ≤ kn m (m + 3) ∧ (v = kn m (m + 5) ∨ v + 1 = u)) ∨
  (u = kn m (m + 5) ∧ v = kn m 0)

theorem mem_frE (m u v : ℕ) : (u, v) ∈ frE m ↔ FL m u v := by
  have hB : (u, v) ∈ frBlocksE m 0 (m + 1) ↔
      ((5 ≤ u ∧ u ≤ 2 * m + 5 ∧ u % 2 = 1 ∧ (v + 1 = u ∨ v = u + 1 ∨ 2 * v + u = 6 * m + 25)) ∨
       (6 ≤ u ∧ u ≤ 2 * m + 6 ∧ u % 2 = 0 ∧ (2 * v + u = 6 * m + 26 ∨ 2 * v + u = 6 * m + 24))) := by
    rw [mem_frBlocksE]
    constructor
    · rintro ⟨t, -, ht, h⟩
      simp only [frBlkE, kn, mem_cons, Prod.mk.injEq, not_mem_nil, or_false] at h
      omega
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · refine ⟨(2 * m + 5 - u) / 2, by omega, by omega, ?_⟩
        simp only [frBlkE, kn, mem_cons, Prod.mk.injEq, not_mem_nil, or_false]
        omega
      · refine ⟨(2 * m + 6 - u) / 2, by omega, by omega, ?_⟩
        simp only [frBlkE, kn, mem_cons, Prod.mk.injEq, not_mem_nil, or_false]
        omega
  have hY : (u, v) ∈ frYchE m (m + 3) ↔ (kn m 1 ≤ u ∧ u ≤ kn m (m + 3) ∧ (v = kn m (m + 5) ∨ v + 1 = u)) ∨
      (u = kn m (m + 5) ∧ v = kn m 0) := by
    rw [mem_frYchE]
    constructor
    · rintro (⟨s, h1, h2, h | h⟩ | h) <;> simp only [Prod.mk.injEq, kn] at h ⊢ <;> omega
    · rintro (⟨h1, h2, h | h⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨u - kn m 0, by simp only [kn] at *; omega, by simp only [kn] at *; omega, Or.inl (by simp only [Prod.mk.injEq, kn] at *; omega)⟩
      · exact Or.inl ⟨u - kn m 0, by simp only [kn] at *; omega, by simp only [kn] at *; omega, Or.inr (by simp only [Prod.mk.injEq, kn] at *; omega)⟩
      · exact Or.inr (by simp only [Prod.mk.injEq, kn] at *; omega)
  rw [frE, mem_append, mem_append, frTailE, mem_append, hB, hY]
  unfold FL
  simp only [or_assoc]

/-- Adjacency of named faces. -/
def AdjF (m x y : ℕ) : Prop := nbr (frE m) (fun p => p == y) x = true

theorem adjF_iff {m x y : ℕ} : AdjF m x y ↔ FL m x y ∨ FL m y x := by
  simp only [AdjF, nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left; simp only at h1 h2; subst h1 h2; exact (mem_frE m _ _).mp he
    · right; simp only at h1 h2; subst h1 h2; exact (mem_frE m _ _).mp he
  · rintro (h | h)
    · exact ⟨(x, y), (mem_frE m _ _).mpr h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨(y, x), (mem_frE m _ _).mpr h, Or.inr ⟨rfl, rfl⟩⟩

theorem adjF_symm {m x y : ℕ} (h : AdjF m x y) : AdjF m y x := by
  rw [adjF_iff] at h ⊢; exact h.symm

macro "fl_unfold" "at" h:ident : tactic =>
  `(tactic| simp only [adjF_iff, FL, frHeadE, kn, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at $h:ident)

/-- Prove `FL m a b` for explicit names. -/
macro "fl" : tactic =>
  `(tactic| (simp only [FL, frHeadE, kn, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq, or_assoc, true_and, and_true, true_or, or_true] <;>
      (repeat' (first | (apply Or.inl; omega; done) | (apply Or.inr))) <;> omega))

/-- Prove `AdjF m a b` for explicit names. -/
macro "adjf" : tactic =>
  `(tactic| (apply adjF_iff.mpr; first | (apply Or.inl; fl; done) | (apply Or.inr; fl; done)))

/-- Split every disjunction in hypothesis `h` into separate goals. -/
macro "split_hypF" h:ident : tactic =>
  `(tactic| (revert $h:ident; simp only [or_imp, and_imp, forall_and]; and_intros <;> intros))

theorem hub_nbrF {m x : ℕ} (h : AdjF m x (kn m (m + 5))) : kn m 0 ≤ x ∧ x ≤ kn m (m + 4) := by
  fl_unfold at h
  omg

theorem no_loopF {m x : ℕ} (h : AdjF m x x) : False := by
  fl_unfold at h
  omg

/-- The wheel face touching ring face `p`, and touching the hub. -/
theorem ring_footF (m p : ℕ) (hp : p < 2 * m + 8) :
    ∃ f, kn m 0 ≤ f ∧ f ≤ kn m (m + 4) ∧ AdjF m f p ∧ AdjF m f (kn m (m + 5)) := by
  rcases (by omega : p ≤ 2 ∨ p = 3 ∨ p = 4 ∨ p = 2 * m + 7 ∨ (5 ≤ p ∧ p ≤ 2 * m + 6)) with h | rfl | rfl | rfl | h
  · refine ⟨kn m 0, by omg, by omg, ?_, by adjf⟩
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl <;> adjf
  · exact ⟨kn m (m + 4), by omg, by omg, by adjf, by adjf⟩
  · exact ⟨kn m (m + 2), by omg, by omg, by adjf, by adjf⟩
  · exact ⟨kn m 1, by omg, by omg, by adjf, by adjf⟩
  · refine ⟨kn m ((2 * m + 9 - p) / 2), by omg, by omg, ?_, by adjf⟩
    apply adjF_iff.mpr; apply Or.inr
    refine Or.inr (Or.inl ?_)
    simp only [kn]
    omega

end FourColor

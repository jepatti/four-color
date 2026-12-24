module

public import FranklinWheel.Index

@[expose] public section

/-!
# Coloring a cycle from lists of two colors

A cycle of length `n` whose vertex `k` may use any color except `B` and `a k` (two choices
each) can be properly colored, unless `n` is odd and all `a k` are equal.
-/

namespace FCT

namespace Map

/-- A color other than `B`, `d` and `p`. -/
def pick3 (B d p : Fin 4) : Fin 4 :=
  if B ≠ 0 ∧ d ≠ 0 ∧ p ≠ 0 then 0 else if B ≠ 1 ∧ d ≠ 1 ∧ p ≠ 1 then 1
  else if B ≠ 2 ∧ d ≠ 2 ∧ p ≠ 2 then 2 else 3

theorem pick3_spec : ∀ B d p : Fin 4, pick3 B d p ≠ B ∧ pick3 B d p ≠ d ∧ pick3 B d p ≠ p := by
  decide

theorem two_others : ∀ B a : Fin 4, B ≠ a → ∃ u v : Fin 4,
    u ≠ B ∧ u ≠ a ∧ v ≠ B ∧ v ≠ a ∧ u ≠ v := by decide

theorem cycle_list {n : ℕ} (hn : 2 ≤ n) (B : Fin 4) (a : ℕ → Fin 4) (ha : ∀ k < n, a k ≠ B)
    (hgood : n % 2 = 0 ∨ ∃ k < n, a k ≠ a 0) :
    ∃ w : ℕ → Fin 4, ∀ k < n, w k ≠ B ∧ w k ≠ a k ∧ w k ≠ w (nxt n k) := by
  by_cases hs : ∃ s < n, a s ≠ a (nxt n s)
  · obtain ⟨s, hsn, hss⟩ := hs
    set t := nxt n s with ht
    have htn : t < n := nxt_lt (by omega) hsn
    let idx : ℕ → ℕ := fun m => if t + m < n then t + m else t + m - n
    let g : ℕ → Fin 4 := fun m => Nat.rec (a s) (fun m gm => pick3 B (a (idx (m + 1))) gm) m
    have g0 : g 0 = a s := rfl
    have gs : ∀ m, g (m + 1) = pick3 B (a (idx (m + 1))) (g m) := fun m => rfl
    let pre : ℕ → ℕ := fun k => if t ≤ k then k - t else k + n - t
    refine ⟨fun k => g (pre k), fun k hk => ?_⟩
    have hik : idx (pre k) = k := by
      simp only [idx, pre]; split_ifs <;> omega
    have hpk : pre k < n := by simp only [pre]; split_ifs <;> omega
    have kB : ∀ m, g m ≠ B := by
      intro m; cases m with
      | zero => rw [g0]; exact ha s hsn
      | succ m => rw [gs]; exact (pick3_spec _ _ _).1
    have ka : ∀ m, g m ≠ a (idx m) := by
      intro m; cases m with
      | zero =>
        rw [g0, show idx 0 = t by simp only [idx]; split_ifs <;> omega, ht]; exact hss
      | succ m => rw [gs]; exact (pick3_spec _ _ _).2.1
    refine ⟨kB _, by have := ka (pre k); rwa [hik] at this, ?_⟩
    show g (pre k) ≠ g (pre (nxt n k))
    by_cases hl : pre k + 1 < n
    · have : pre (nxt n k) = pre k + 1 := by
        simp only [pre, nxt] at hl ⊢; split_ifs at hl ⊢ <;> omega
      rw [this, gs]; exact (pick3_spec _ _ _).2.2.symm
    · have ht' : t = if s + 1 = n then 0 else s + 1 := by rw [ht]; rfl
      have ek : k = s := by
        have hpre : pre k = n - 1 := by omega
        simp only [pre] at hpre
        split_ifs at hpre ht' <;> omega
      have e0 : pre (nxt n k) = 0 := by
        rw [ek, ← ht]; simp only [pre]; simp
      rw [e0, g0]
      have := ka (pre k)
      rw [hik] at this
      rw [ek] at this ⊢
      exact this
  · push Not at hs
    have all : ∀ k < n, a k = a 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have := hs k (by omega)
        rw [show nxt n k = k + 1 by unfold nxt; split_ifs <;> omega] at this
        rw [← this, ih (by omega)]
    rcases hgood with he | ⟨k, hk, hne⟩
    · obtain ⟨u, v, h1, h2, h3, h4, h5⟩ := two_others B (a 0) (ha 0 (by omega)).symm
      refine ⟨fun k => if k % 2 = 0 then u else v, fun k hk => ?_⟩
      rw [all k hk]
      by_cases hk2 : k % 2 = 0
      · have : nxt n k % 2 = 1 := by unfold nxt; split_ifs <;> omega
        simp only [hk2, this, ite_true]; exact ⟨h1, h2, h5⟩
      · have : nxt n k % 2 = 0 := by unfold nxt; split_ifs <;> omega
        simp only [hk2, this, ite_true, ite_false]; exact ⟨h3, h4, h5.symm⟩
    · exact absurd (all k hk) hne

end Map

end FCT

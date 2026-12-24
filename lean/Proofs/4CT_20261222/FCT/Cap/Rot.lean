module

public import FCT.Cap.Block

@[expose] public section

/-! Rotation facts: rotations act on the standard positions, compose mod n, and leave the
word charge unchanged. -/
namespace FCT.Cap
open FCT.LD FCT.Map

theorem rotP_mod (n k p : ℕ) : rotP n (k % n) p = rotP n k p := by
  unfold rotP
  split_ifs
  · rfl
  · congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · congr 1; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  · congr 2; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

theorem rotP_lt {n : ℕ} (hn : 0 < n) (j : ℕ) {p : ℕ} (hp : p < 1 + 5 * n) : rotP n j p < 1 + 5 * n := by
  unfold rotP
  split_ifs with h0 h1 h2
  · omega
  · have := Nat.mod_lt (p - 1 + j) hn; omega
  · have := Nat.mod_lt (p - 1 - n + j) hn; omega
  · have := Nat.mod_lt ((p - 1 - 2 * n) / 3 + j) hn
    have := Nat.mod_lt (p - 1 - 2 * n) (show 0 < 3 by norm_num)
    have h3 : (p - 1 - 2 * n) / 3 < n := by omega
    omega

/-- summing `f ((j + r) % n)` over `r < n` is summing `f` -/
theorem sum_rot {n : ℕ} (hn : 0 < n) (j : ℕ) (f : ℕ → ℤ) :
    ∑ r ∈ Finset.range n, f ((j + r) % n) = ∑ r ∈ Finset.range n, f r := by
  apply Finset.sum_nbij (fun r => (j + r) % n)
  · intro r _; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  · intro a ha b hb h
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have h' : (j + a) % n = (j + b) % n := h
    have := Nat.ModEq.add_left_cancel' j h'
    simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
  · intro b hb
    simp only [Finset.coe_range, Set.mem_Iio] at hb
    refine ⟨(b + n - j % n) % n, ?_, ?_⟩
    · simp only [Finset.coe_range, Set.mem_Iio]; exact Nat.mod_lt _ hn
    · show (j + (b + n - j % n) % n) % n = b
      have hj := Nat.mod_lt j hn
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : j + (b + n - j % n) = (j / n) * n + (b + n) := by
        have := Nat.div_add_mod' j n; omega
      rw [this, Nat.mul_comm, Nat.mul_add_mod, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · intro r _; rfl

theorem word_rot {n : ℕ} (hn : 0 < n) (tab : List (Option Cons × Option Cons)) (w : ℕ → ℕ) (j : ℕ) :
    wordCharge n tab (fun p => w (rotP n j p)) = wordCharge n tab w := by
  rw [word_eq, word_eq]
  congr 1
  have e : ∀ r, lsum (fun p => w (rotP n j (rotP n r p))) (tabPats tab) =
      (fun k => lsum (fun p => w (rotP n k p)) (tabPats tab)) ((j + r) % n) := by
    intro r; simp only [rotP_comp hn, rotP_mod]
  simp only [e]
  exact sum_rot hn j (fun k => lsum (fun p => w (rotP n k p)) (tabPats tab))
end FCT.Cap

module

public import FCT.Cap.Basic

@[expose] public section

/-! Block caps: one kernel search bounds the outlet sums of several rotations at once
(a single rotation = a cap; all rotations = the exact check of a whole wheel). -/
namespace FCT.Cap
open FCT.LD FCT.Map

/-- a pattern read in the frame rotated by `r` -/
def rotPat (n r : ℕ) (P : Pat) : Pat := (P.1, P.2.map (fun c => (rotP n r c.1, c.2)))

theorem fits_rotPat (n r : ℕ) (P : Pat) (w : ℕ → ℕ) :
    (rotPat n r P).fits w = P.fits (fun p => w (rotP n r p)) := by
  simp only [rotPat, Pat.fits, List.all_map]; rfl

theorem lsum_rot (n r : ℕ) (w : ℕ → ℕ) : ∀ ps : List Pat,
    lsum w (ps.map (rotPat n r)) = lsum (fun p => w (rotP n r p)) ps
  | [] => rfl
  | P :: ps => by simp only [List.map_cons, lsum, fits_rotPat, lsum_rot n r w ps]; rfl

/-- rotations compose -/
theorem rotP_comp {n : ℕ} (hn : 0 < n) (j r p : ℕ) : rotP n j (rotP n r p) = rotP n (j + r) p := by
  unfold rotP
  by_cases h0 : p = 0
  · simp [h0]
  by_cases h1 : p ≤ n
  · have : 1 + (p - 1 + r) % n ≠ 0 := by omega
    have h2 : 1 + (p - 1 + r) % n ≤ n := by have := Nat.mod_lt (p - 1 + r) hn; omega
    simp only [h0, h1, this, h2, ite_false, ite_true]
    congr 1
    rw [show 1 + (p - 1 + r) % n - 1 = (p - 1 + r) % n by omega, Nat.mod_add_mod]
    congr 1; omega
  by_cases h2 : p ≤ 2 * n
  · have m := Nat.mod_lt (p - 1 - n + r) hn
    have a1 : 1 + n + (p - 1 - n + r) % n ≠ 0 := by omega
    have a2 : ¬ (1 + n + (p - 1 - n + r) % n ≤ n) := by omega
    have a3 : 1 + n + (p - 1 - n + r) % n ≤ 2 * n := by omega
    simp only [h0, h1, h2, a1, a2, a3, ite_false, ite_true]
    congr 1
    rw [show 1 + n + (p - 1 - n + r) % n - 1 - n = (p - 1 - n + r) % n by omega, Nat.mod_add_mod]
    congr 1; omega
  · have m := Nat.mod_lt ((p - 1 - 2 * n) / 3 + r) hn
    have m3 := Nat.mod_lt (p - 1 - 2 * n) (show 0 < 3 by norm_num)
    set q := ((p - 1 - 2 * n) / 3 + r) % n
    set s := (p - 1 - 2 * n) % 3
    have a1 : 1 + 2 * n + 3 * q + s ≠ 0 := by omega
    have a2 : ¬ (1 + 2 * n + 3 * q + s ≤ n) := by omega
    have a3 : ¬ (1 + 2 * n + 3 * q + s ≤ 2 * n) := by omega
    simp only [h0, h1, h2, a1, a2, a3, ite_false]
    have e1 : (1 + 2 * n + 3 * q + s - 1 - 2 * n) / 3 = q := by omega
    have e2 : (1 + 2 * n + 3 * q + s - 1 - 2 * n) % 3 = s := by omega
    rw [e1, e2]
    simp only [q]
    rw [Nat.mod_add_mod, show (p - 1 - 2 * n) / 3 + r + j = (p - 1 - 2 * n) / 3 + (j + r) by omega]
end FCT.Cap

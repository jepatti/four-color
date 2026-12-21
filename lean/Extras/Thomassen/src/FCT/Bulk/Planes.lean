import FCT.Bulk.Bits

/-!
# Digit planes and permutations determined by planes

`digit i q` is the base-3 digit `q` of `i` (the code of difference digit `q + 1`).
`plane n q c` is the set of indices `< 3 ^ n` with digit `q` equal to `c` (`testBit_plane`).
A bit permutation that maps every digit plane as a map `g` on indices would is that map on all
indices `< 3 ^ n` (`perm_of_planes`): this is how kernel-checked plane identities give index facts.

Ours; nothing here comes from the Lean port.
-/

namespace FCT.Bulk

/-- Base-3 digit `q` of `i`. -/
def digit (i q : ℕ) : ℕ := i / 3 ^ q % 3

theorem digit_lt (i q : ℕ) : digit i q < 3 := Nat.mod_lt _ (by norm_num)

theorem pow3_lt_two_pow64 {m : ℕ} (hm : m ≤ 40) : 3 ^ m < 2 ^ 64 :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hm) (by norm_num)

theorem testBit_plane {n q c : ℕ} (hn : n ≤ 40) (hq : q < n) (hc : c < 3) (i : ℕ) :
    (plane n q c).testBit i = decide (i < 3 ^ n ∧ digit i q = c) := by
  unfold plane
  have hx : Nat.shiftLeft (ones (3 ^ q)) (c * 3 ^ q) < 2 ^ (3 ^ (q + 1)) := by
    change ones (3 ^ q) <<< (c * 3 ^ q) < _
    rw [Nat.shiftLeft_eq]
    have h1 : ones (3 ^ q) < 2 ^ (3 ^ q) := by
      unfold ones; show (1 <<< 3 ^ q) - 1 < _
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (by positivity) one_pos
    calc ones (3 ^ q) * 2 ^ (c * 3 ^ q) < 2 ^ (3 ^ q) * 2 ^ (c * 3 ^ q) :=
          Nat.mul_lt_mul_of_pos_right h1 (by positivity)
      _ = 2 ^ ((c + 1) * 3 ^ q) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (3 ^ (q + 1)) := Nat.pow_le_pow_right (by norm_num) (by
          rw [pow_succ, mul_comm (3 ^ q) 3]; exact Nat.mul_le_mul_right _ (by omega))
  rw [testBit_rep _ _ _ hx (pow3_lt_two_pow64 (by omega))]
  have hpow : 3 ^ (q + 1) * 3 ^ (n - (q + 1)) = 3 ^ n := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  change (decide (i < 3 ^ n) && (ones (3 ^ q) <<< (c * 3 ^ q)).testBit (i % 3 ^ (q + 1))) = _
  rw [Nat.testBit_shiftLeft, testBit_ones]
  set m := i % 3 ^ (q + 1) with hm
  have hmq : m / 3 ^ q = digit i q := by
    rw [hm, pow_succ, Nat.mod_mul_right_div_self]; rfl
  have key : (decide (m ≥ c * 3 ^ q) && decide (m - c * 3 ^ q < 3 ^ q)) = decide (digit i q = c) := by
    rw [← hmq]
    have h3 : 0 < 3 ^ q := by positivity
    by_cases h1 : c * 3 ^ q ≤ m
    · by_cases h2 : m - c * 3 ^ q < 3 ^ q
      · have : m / 3 ^ q = c := by
          apply Nat.div_eq_of_lt_le h1
          have : (c + 1) * 3 ^ q = c * 3 ^ q + 3 ^ q := by ring
          omega
        simp [h1, h2, this]
      · have : m / 3 ^ q ≠ c := by
          intro he
          have := Nat.lt_mul_div_succ m h3
          rw [he] at this
          have : 3 ^ q * (c + 1) = c * 3 ^ q + 3 ^ q := by ring
          omega
        simp [h1, h2, this]
    · have : m / 3 ^ q ≠ c := by
        intro he
        have := Nat.div_mul_le_self m (3 ^ q)
        rw [he] at this
        omega
      simp [h1, this]
  rw [key]
  simp [Bool.decide_and]

/-- Indices `< 3 ^ n` are determined by their digits. -/
theorem eq_of_digits : ∀ (n a b : ℕ), a < 3 ^ n → b < 3 ^ n → (∀ q < n, digit a q = digit b q) → a = b
  | 0, a, b, ha, hb, _ => by simp at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (by omega)
    simp only [digit, pow_zero, Nat.div_one] at h0
    have ih := eq_of_digits n (a / 3) (b / 3) (by rw [pow_succ] at ha; omega)
      (by rw [pow_succ] at hb; omega) (by
        intro q hq
        have := h (q + 1) (by omega)
        simp only [digit, pow_succ, ← Nat.div_div_eq_div_mul] at this ⊢
        rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm (3 ^ q) 3,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this)
    omega

/-- **Permutations from plane identities.** -/
theorem perm_of_planes {n : ℕ} (hn : n ≤ 40) {F : ℕ → ℕ} {f g : ℕ → ℕ}
    (hF : ∀ S i, (F S).testBit i = S.testBit (f i))
    (hall : F (ones (3 ^ n)) = ones (3 ^ n))
    (hg : ∀ i < 3 ^ n, g i < 3 ^ n)
    (hpl : ∀ q < n, ∀ c < 3, ∀ i < 3 ^ n, (F (plane n q c)).testBit i = decide (digit (g i) q = c)) :
    ∀ i < 3 ^ n, f i = g i := by
  intro i hi
  have hfi : f i < 3 ^ n := by
    have := hF (ones (3 ^ n)) i
    rw [hall, testBit_ones, testBit_ones] at this
    exact of_decide_eq_true (this.symm.trans (decide_eq_true hi))
  apply eq_of_digits n _ _ hfi (hg i hi)
  intro q hq
  have := hpl q hq (digit (g i) q) (digit_lt _ _) i hi
  rw [hF, testBit_plane hn hq (digit_lt _ _)] at this
  simp only [decide_true, decide_eq_true_eq] at this
  exact this.2

end FCT.Bulk

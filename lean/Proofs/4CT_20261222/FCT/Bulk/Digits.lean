module

public import FCT.Bulk.Planes

@[expose] public section

/-!
# Words as indices: counts of nonzero digits, rebuilding from digits, toggles

A word of length `n` is an index `i < 3 ^ n`; digit `q` is `digit i q` (code `0, 1, 2` for
difference digit `1, 2, 3`). `cnt i r` counts the nonzero digits below `r`. `togI n s i` swaps codes
`1 ↔ 2` at the `s`-th nonzero digit (`s ≥ 1`); `togB n j s` does it only for words with `j`
nonzero digits. The counting planes and `eform` have the expected bits (`testBit_cntF`,
`testBit_eform`), and bit permutations commute with them (`perm_cntF`, `perm_eform`).
-/

namespace FCT.Bulk

def cnt (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => cnt i r + (if digit i r = 0 then 0 else 1)

def fromDigits (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => fromDigits f r + f r * 3 ^ r

theorem fromDigits_lt (f : ℕ → ℕ) (hf : ∀ q, f q < 3) : ∀ r, fromDigits f r < 3 ^ r
  | 0 => by simp [fromDigits]
  | r + 1 => by
    simp only [fromDigits, pow_succ]
    have := fromDigits_lt f hf r
    have h2 : f r ≤ 2 := by have := hf r; omega
    nlinarith

theorem digit_fromDigits (f : ℕ → ℕ) (hf : ∀ q, f q < 3) :
    ∀ r q, q < r → digit (fromDigits f r) q = f q
  | 0, q, h => absurd h (by omega)
  | r + 1, q, h => by
    simp only [fromDigits, digit]
    have hlt := fromDigits_lt f hf r
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hq | hq
    · have e : 3 ^ r = 3 ^ (r - q) * 3 ^ q := by rw [← pow_add]; congr 1; omega
      rw [e, ← mul_assoc, Nat.add_mul_div_right _ _ (by positivity)]
      have e2 : 3 ^ (r - q) = 3 * 3 ^ (r - q - 1) := by rw [← pow_succ']; congr 1; omega
      rw [e2, show f r * (3 * 3 ^ (r - q - 1)) = 3 * (f r * 3 ^ (r - q - 1)) by ring,
        Nat.add_mul_mod_self_left]
      exact digit_fromDigits f hf r q hq
    · subst hq
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt (hf q)]

/-- Toggle codes `1 ↔ 2` at the `s`-th nonzero digit. -/
def togI (n s i : ℕ) : ℕ :=
  fromDigits (fun q => if digit i q ≠ 0 ∧ cnt i q + 1 = s then 3 - digit i q else digit i q) n

/-- Toggle in block `j` only. -/
def togB (n j s i : ℕ) : ℕ := if cnt i n = j then togI n s i else i

theorem togI_digit_lt (i s q : ℕ) :
    (if digit i q ≠ 0 ∧ cnt i q + 1 = s then 3 - digit i q else digit i q) < 3 := by
  have := digit_lt i q
  split_ifs <;> omega

theorem togB_lt {n j s i : ℕ} (hi : i < 3 ^ n) : togB n j s i < 3 ^ n := by
  unfold togB togI; split_ifs
  · exact fromDigits_lt _ (fun q => togI_digit_lt i s q) n
  · exact hi

theorem digit_togB {n j s i q : ℕ} (hq : q < n) :
    digit (togB n j s i) q =
      if cnt i n = j ∧ digit i q ≠ 0 ∧ cnt i q + 1 = s then swapc (digit i q) else digit i q := by
  unfold togB togI
  have hd := digit_lt i q
  by_cases hj : cnt i n = j
  · rw [ite_eq_left hj, digit_fromDigits _ (fun q => togI_digit_lt i s q) n q hq]
    by_cases h2 : digit i q ≠ 0 ∧ cnt i q + 1 = s
    · rw [ite_eq_left h2, ite_eq_left ⟨hj, h2⟩]
      have : digit i q = 1 ∨ digit i q = 2 := by omega
      rcases this with h | h <;> rw [h] <;> rfl
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 h.2)]
  · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.1)]

/-! ### Counting planes -/

/-- Recursive form of the counting planes. -/
def cntF (pl : ℕ → ℕ → ℕ) (all : ℕ) : ℕ → ℕ → ℕ
  | 0, t => if t = 0 then all else 0
  | r + 1, t => Nat.lor (Nat.land (cntF pl all r t) (pl r 0))
      (if t = 0 then 0 else Nat.land (cntF pl all r (t - 1)) (Nat.lor (pl r 1) (pl r 2)))

theorem cntF_zero_of_lt (pl : ℕ → ℕ → ℕ) (all : ℕ) : ∀ r t, r < t → cntF pl all r t = 0
  | 0, t, h => by simp [cntF]; omega
  | r + 1, t, h => by
    simp only [cntF]
    rw [cntF_zero_of_lt pl all r t (by omega), ite_eq_right (by omega),
      cntF_zero_of_lt pl all r (t - 1) (by omega)]
    change ((0 : ℕ) &&& _) ||| ((0 : ℕ) &&& _) = 0; simp

theorem cntPl_getD (pl : ℕ → ℕ → ℕ) (all : ℕ) : ∀ r t, (cntPl pl all r).getD t 0 = cntF pl all r t
  | 0, t => by
    rcases t with _ | t <;> simp [cntPl, cntF]
  | r + 1, t => by
    simp only [cntPl, cntF]
    by_cases ht : t < r + 2
    · rw [List.getD_eq_getElem _ _ (by simp [ht])]
      simp only [List.getElem_map, List.getElem_range]
      rw [cntPl_getD pl all r t, cntPl_getD pl all r (t - 1)]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
      rw [cntF_zero_of_lt pl all r t (by omega), ite_eq_right (by omega),
        cntF_zero_of_lt pl all r (t - 1) (by omega)]
      change 0 = ((0 : ℕ) &&& _) ||| ((0 : ℕ) &&& _); simp

theorem cnt_le (i : ℕ) : ∀ r, cnt i r ≤ r
  | 0 => le_rfl
  | r + 1 => by simp only [cnt]; have := cnt_le i r; split_ifs <;> omega

theorem testBit_cntF {n : ℕ} (hn : n ≤ 40) (i : ℕ) :
    ∀ r, r ≤ n → ∀ t, (cntF (plane n) (ones (3 ^ n)) r t).testBit i =
      decide (i < 3 ^ n ∧ cnt i r = t)
  | 0, _, t => by
    simp only [cntF, cnt]
    split_ifs with h
    · subst h; rw [testBit_ones]; simp
    · simp [Nat.zero_testBit, Ne.symm h]
  | r + 1, hr, t => by
    simp only [cntF]
    have ih := testBit_cntF hn i r (by omega)
    have p0 := testBit_plane hn (show r < n by omega) (show 0 < 3 by norm_num) i
    have p1 := testBit_plane hn (show r < n by omega) (show 1 < 3 by norm_num) i
    have p2 := testBit_plane hn (show r < n by omega) (show 2 < 3 by norm_num) i
    have hd := digit_lt i r
    by_cases ht : t = 0
    · subst ht
      simp only [ite_true]
      change ((cntF _ _ r 0 &&& plane n r 0) ||| 0).testBit i = _
      rw [Nat.testBit_or, Nat.testBit_and, ih, p0, Nat.zero_testBit]
      simp only [cnt]
      by_cases hi : i < 3 ^ n
      · by_cases h0 : digit i r = 0 <;> simp [hi, h0]
      · simp [hi]
    · rw [ite_eq_right ht]
      change ((cntF _ _ r t &&& plane n r 0) |||
          (cntF _ _ r (t - 1) &&& (plane n r 1 ||| plane n r 2))).testBit i = _
      rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_or, ih, ih, p0, p1, p2]
      simp only [cnt]
      by_cases hi : i < 3 ^ n
      · by_cases h0 : digit i r = 0
        · simp [hi, h0]
        · have : digit i r = 1 ∨ digit i r = 2 := by omega
          rcases this with h | h <;> simp [hi, h] <;> omega
      · simp [hi]

/-! ### Bit permutations commute with the bitwise operations -/

section perm
variable {F : ℕ → ℕ} {f : ℕ → ℕ} (hF : ∀ S i, (F S).testBit i = S.testBit (f i))
include hF

theorem perm_land (a b : ℕ) : F (Nat.land a b) = Nat.land (F a) (F b) := by
  apply Nat.eq_of_testBit_eq; intro i
  change (F (a &&& b)).testBit i = ((F a) &&& (F b)).testBit i
  rw [hF, Nat.testBit_and, Nat.testBit_and, hF, hF]

theorem perm_lor (a b : ℕ) : F (Nat.lor a b) = Nat.lor (F a) (F b) := by
  apply Nat.eq_of_testBit_eq; intro i
  change (F (a ||| b)).testBit i = ((F a) ||| (F b)).testBit i
  rw [hF, Nat.testBit_or, Nat.testBit_or, hF, hF]

theorem perm_xor (a b : ℕ) : F (Nat.xor a b) = Nat.xor (F a) (F b) := by
  apply Nat.eq_of_testBit_eq; intro i
  change (F (a ^^^ b)).testBit i = ((F a) ^^^ (F b)).testBit i
  rw [hF, Nat.testBit_xor, Nat.testBit_xor, hF, hF]

theorem perm_zero : F 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [hF]; simp

theorem perm_diff (a b : ℕ) : F (diff a b) = diff (F a) (F b) := by
  unfold diff; rw [perm_xor hF, perm_land hF]

theorem perm_cntF (pl : ℕ → ℕ → ℕ) (all : ℕ) :
    ∀ r t, F (cntF pl all r t) = cntF (fun q c => F (pl q c)) (F all) r t
  | 0, t => by simp only [cntF]; split_ifs; rfl; exact perm_zero hF
  | r + 1, t => by
    simp only [cntF]
    rw [perm_lor hF, perm_land hF, perm_cntF pl all r t]
    split_ifs
    · rw [perm_zero hF]
    · rw [perm_land hF, perm_lor hF, perm_cntF pl all r (t - 1)]

end perm

end FCT.Bulk

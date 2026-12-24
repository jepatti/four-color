module

public import FCT.Wheel.Table

@[expose] public section

/-!
# Rotating patterns and words

The letters of a hub of degree `n` are its spokes `0 … n-1`, its hats and its fans, three to a spoke.
`rotK n r` turns a pattern by `r` spokes, `turn n r` turns a word, and one undoes the other.
-/
namespace FCT.Wheel
open FCT.LD Finset

/-- the letter `u` turned by `r` spokes -/
def rotL (n r u : ℕ) : ℕ :=
  if u < n then (u + r) % n else if u < 2 * n then n + (u - n + r) % n
  else 2 * n + 3 * (((u - 2 * n) / 3 + r) % n) + (u - 2 * n) % 3

def turn (n r : ℕ) (c : ℕ → ℕ) : ℕ → ℕ := fun u => c (rotL n r u)

/-- turn the lowest `w` bits left by `s` -/
def rotB (w s x : ℕ) : ℕ := Nat.lor (Nat.mod (Nat.shiftLeft x s) (Nat.pow 2 w)) (Nat.shiftRight x (Nat.sub w s))

def rotK (n r K : ℕ) : ℕ :=
  Nat.lor (rotB (5 * n) (5 * r) (Nat.mod K (Nat.pow 2 (5 * n))))
    (Nat.lor (Nat.shiftLeft (rotB (5 * n) (5 * r) (Nat.mod (Nat.shiftRight K (5 * n)) (Nat.pow 2 (5 * n)))) (5 * n))
      (Nat.shiftLeft (rotB (15 * n) (15 * r) (Nat.shiftRight K (10 * n))) (10 * n)))

theorem rotB_testBit {w s x : ℕ} (hs : s < w) (hx : x < 2 ^ w) {i : ℕ} (hi : i < w) :
    (rotB w s x).testBit ((i + s) % w) = x.testBit i := by
  show (((x <<< s) % 2 ^ w) ||| (x >>> (w - s))).testBit _ = _
  rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : i + s < w
  · rw [Nat.mod_eq_of_lt h, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (show w ≤ w - s + (i + s) by omega)))]
    simp [h]
  · have e : (i + s) % w = i + s - w := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e]
    have h1 : ¬ s ≤ i + s - w := by omega
    simp only [ge_iff_le, h1, decide_false, Bool.false_and, Bool.and_false, Bool.false_or]
    congr 1; omega

theorem rotB_lt {w s x : ℕ} (_hs : s < w) (hx : x < 2 ^ w) : rotB w s x < 2 ^ w := by
  apply Nat.or_lt_two_pow (Nat.mod_lt _ (by positivity))
  show x >>> (w - s) < _
  rw [Nat.shiftRight_eq_div_pow]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hx

theorem mod_digit (k n x a : ℕ) (ha : a < k) : (k * x + a) % (k * n) = k * (x % n) + a := by
  rw [Nat.mod_mul, Nat.mul_add_mod, Nat.mod_eq_of_lt ha, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, Nat.add_zero, Nat.add_comm]

theorem rotK_testBit {n r K : ℕ} (hr : r < n) (hK : K < 2 ^ (25 * n)) {u a : ℕ} (hu : u < 5 * n) (ha : a < 5) :
    (rotK n r K).testBit (5 * rotL n r u + a) = K.testBit (5 * u + a) := by
  have m1 : K % 2 ^ (5 * n) < 2 ^ (5 * n) := Nat.mod_lt _ (by positivity)
  have m2 : (K >>> (5 * n)) % 2 ^ (5 * n) < 2 ^ (5 * n) := Nat.mod_lt _ (by positivity)
  have m3 : K >>> (10 * n) < 2 ^ (15 * n) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact lt_of_lt_of_le hK (Nat.pow_le_pow_right (by norm_num) (by omega))
  have b1 := rotB_lt (show 5 * r < 5 * n by omega) m1
  have b2 := rotB_lt (show 5 * r < 5 * n by omega) m2
  have e5 : ∀ j < n, 5 * ((j + r) % n) + a = (5 * j + a + 5 * r) % (5 * n) := fun j _ => by
    rw [← mod_digit 5 n (j + r) a ha]; congr 1; ring
  show (rotB (5 * n) (5 * r) (K % 2 ^ (5 * n)) ||| ((rotB (5 * n) (5 * r) ((K >>> (5 * n)) % 2 ^ (5 * n)) <<< (5 * n)) |||
    (rotB (15 * n) (15 * r) (K >>> (10 * n)) <<< (10 * n)))).testBit _ = _
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  unfold rotL
  split_ifs with h1 h2
  · have hm := Nat.mod_lt (u + r) (show 0 < n by omega)
    have g1 : ¬ 5 * n ≤ 5 * ((u + r) % n) + a := by omega
    have g2 : ¬ 10 * n ≤ 5 * ((u + r) % n) + a := by omega
    simp only [ge_iff_le, g1, g2, decide_false, Bool.false_and, Bool.or_false]
    rw [e5 u h1, rotB_testBit (by omega) m1 (by omega), Nat.testBit_mod_two_pow]
    simp; omega
  · have hm := Nat.mod_lt (u - n + r) (show 0 < n by omega)
    have g1 : 5 * n ≤ 5 * (n + (u - n + r) % n) + a := by omega
    have g2 : ¬ 10 * n ≤ 5 * (n + (u - n + r) % n) + a := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le b1 (Nat.pow_le_pow_right (by norm_num) g1))]
    simp only [ge_iff_le, g1, g2, decide_false, decide_true, Bool.false_and, Bool.or_false, Bool.true_and, Bool.false_or]
    rw [show 5 * (n + (u - n + r) % n) + a - 5 * n = 5 * ((u - n + r) % n) + a by omega, e5 (u - n) (by omega),
      rotB_testBit (by omega) m2 (by omega), Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have : 5 * (u - n) + a < 5 * n := by omega
    simp only [this, decide_true, Bool.true_and]; congr 1; omega
  · set j := (u - 2 * n) / 3 with hj
    set k := (u - 2 * n) % 3 with hk
    have hk3 : k < 3 := Nat.mod_lt _ (by norm_num)
    have hu3 : u = 2 * n + 3 * j + k := by omega
    have hjn : j < n := by omega
    have hm := Nat.mod_lt (j + r) (show 0 < n by omega)
    have g1 : 5 * n ≤ 5 * (2 * n + 3 * ((j + r) % n) + k) + a := by omega
    have g2 : 10 * n ≤ 5 * (2 * n + 3 * ((j + r) % n) + k) + a := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le b1 (Nat.pow_le_pow_right (by norm_num) g1)),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b2 (Nat.pow_le_pow_right (by norm_num) (show 5 * n ≤ _ by omega)))]
    simp only [ge_iff_le, g2, decide_true, Bool.true_and, Bool.false_or, Bool.and_false]
    have e : 5 * (2 * n + 3 * ((j + r) % n) + k) + a - 10 * n = (15 * j + (5 * k + a) + 15 * r) % (15 * n) := by
      rw [show 15 * j + (5 * k + a) + 15 * r = 15 * (j + r) + (5 * k + a) by ring, mod_digit 15 n _ _ (by omega)]
      omega
    rw [e, rotB_testBit (by omega) m3 (by omega), Nat.testBit_shiftRight]
    congr 1; omega

theorem rotL_lt {n r u : ℕ} (hr : r < n) (_hu : u < 5 * n) : rotL n r u < 5 * n := by
  have hn : 0 < n := by omega
  unfold rotL
  split_ifs
  · have := Nat.mod_lt (u + r) hn; omega
  · have := Nat.mod_lt (u - n + r) hn; omega
  · have := Nat.mod_lt ((u - 2 * n) / 3 + r) hn; have := Nat.mod_lt (u - 2 * n) (show 0 < 3 by norm_num); omega

/-- turning by `n - r` undoes turning by `r` -/
theorem rotL_inv {n r u : ℕ} (hr : r < n) (hu : u < 5 * n) : rotL n r (rotL n (n - r) u) = u := by
  have hn : 0 < n := by omega
  have key : ∀ i < n, ((i + (n - r)) % n + r) % n = i := fun i hi => by
    rw [Nat.mod_add_mod, show i + (n - r) + r = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  by_cases h1 : u < n
  · have h := Nat.mod_lt (u + (n - r)) hn
    simp only [rotL, h1, h, ite_true]; exact key u h1
  by_cases h2 : u < 2 * n
  · have h := Nat.mod_lt (u - n + (n - r)) hn
    have g1 : ¬ n + (u - n + (n - r)) % n < n := by omega
    have g2 : n + (u - n + (n - r)) % n < 2 * n := by omega
    simp only [rotL, h1, h2, g1, g2, ite_true, ite_false, Nat.add_sub_cancel_left]
    rw [key (u - n) (by omega)]; omega
  · have h := Nat.mod_lt ((u - 2 * n) / 3 + (n - r)) hn
    have h3 := Nat.mod_lt (u - 2 * n) (show 0 < 3 by norm_num)
    set q := ((u - 2 * n) / 3 + (n - r)) % n with hq
    have g1 : ¬ 2 * n + 3 * q + (u - 2 * n) % 3 < n := by omega
    have g2 : ¬ 2 * n + 3 * q + (u - 2 * n) % 3 < 2 * n := by omega
    simp only [rotL, h1, h2, ← hq, g1, g2, ite_false]
    rw [show (2 * n + 3 * q + (u - 2 * n) % 3 - 2 * n) / 3 = q by omega, show (2 * n + 3 * q + (u - 2 * n) % 3 - 2 * n) % 3 = (u - 2 * n) % 3 by omega,
      hq, key _ (by omega)]
    omega

theorem rotK_lt {n r K : ℕ} (hr : r < n) (hK : K < 2 ^ (25 * n)) : rotK n r K < 2 ^ (25 * n) := by
  have m1 : K % 2 ^ (5 * n) < 2 ^ (5 * n) := Nat.mod_lt _ (by positivity)
  have m2 : (K >>> (5 * n)) % 2 ^ (5 * n) < 2 ^ (5 * n) := Nat.mod_lt _ (by positivity)
  have m3 : K >>> (10 * n) < 2 ^ (15 * n) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact lt_of_lt_of_le hK (Nat.pow_le_pow_right (by norm_num) (by omega))
  apply Nat.or_lt_two_pow
  · exact lt_of_lt_of_le (rotB_lt (by omega) m1) (Nat.pow_le_pow_right (by norm_num) (by omega))
  · apply Nat.or_lt_two_pow
    · rw [show ∀ x y, Nat.shiftLeft x y = x * 2 ^ y from fun x y => Nat.shiftLeft_eq x y, show 25 * n = 20 * n + 5 * n by ring, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (rotB_lt (by omega) m2) (Nat.pow_le_pow_right (by norm_num) (by omega))) (by positivity)
    · rw [show ∀ x y, Nat.shiftLeft x y = x * 2 ^ y from fun x y => Nat.shiftLeft_eq x y, show 25 * n = 15 * n + 10 * n by ring, pow_add]
      exact Nat.mul_lt_mul_of_pos_right (rotB_lt (by omega) m3) (by positivity)

/-- a word fits the turned pattern when the turned word fits the pattern -/
theorem fit_rot {n r K : ℕ} (hr : r < n) (hK : K < 2 ^ (25 * n)) {c : ℕ → ℕ} (hc : ∀ u, c u < 5) :
    Fit c (rotK n r K) ↔ Fit (turn n r c) K := by
  have hout : ∀ K, K < 2 ^ (25 * n) → ∀ u a, 5 * n ≤ u → K.testBit (5 * u + a) = false := fun K hK u a h =>
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hK (Nat.pow_le_pow_right (by norm_num) (by omega)))
  constructor
  · intro h u
    by_cases hu : u < 5 * n
    · unfold turn; rw [← rotK_testBit hr hK hu (hc _)]; exact h _
    · exact hout K hK _ _ (by omega)
  · intro h u
    by_cases hu : u < 5 * n
    · by_cases h0 : r = 0
      · have h' := h u
        have hf : rotL n r u = u := by
          subst h0; unfold rotL
          split_ifs with h1 h2
          · exact Nat.mod_eq_of_lt h1
          · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]; omega
        rw [← rotK_testBit hr hK hu (show turn n r c u < 5 from hc _), hf] at h'
        simpa only [turn, hf] using h'
      · have hv := rotL_lt (n := n) (r := n - r) (by omega) hu
        have h' := h (rotL n (n - r) u)
        rw [← rotK_testBit hr hK hv (show turn n r c _ < 5 from hc _), turn, rotL_inv hr hu] at h'
        exact h'
    · exact hout _ (rotK_lt hr hK) _ _ (by omega)

/-- all turns of a list of patterns -/
noncomputable def turns (n k : ℕ) (l : List ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) []
    (fun r t => List.rec (motive := fun _ => List ℕ) t (fun K _ o => rotK n r K :: o) l) k

theorem turns_succ (n k : ℕ) (l : List ℕ) : turns n (k + 1) l = l.map (rotK n k) ++ turns n k l := by
  show List.rec (motive := fun _ => List ℕ) (turns n k l) (fun K _ o => rotK n k K :: o) l = _
  generalize turns n k l = t
  induction l with
  | nil => rfl
  | cons K l ih => rw [List.map_cons, List.cons_append, ← ih]

theorem turns_lt {n : ℕ} {l : List ℕ} (hl : ∀ K ∈ l, K < 2 ^ (25 * n)) : ∀ k ≤ n, ∀ K ∈ turns n k l, K < 2 ^ (25 * n)
  | 0, _, K, h => by simp [turns] at h
  | k + 1, hk, K, h => by
    rw [turns_succ] at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨K', h', rfl⟩ := List.mem_map.mp h; exact rotK_lt (by omega) (hl K' h')
    · exact turns_lt hl k (by omega) K h

theorem fits_map_rot {n r : ℕ} (hr : r < n) {c : ℕ → ℕ} (hc : ∀ u, c u < 5) : ∀ l : List ℕ, (∀ K ∈ l, K < 2 ^ (25 * n)) →
    fits c (l.map (rotK n r)) = fits (turn n r c) l
  | [], _ => rfl
  | K :: l, h => by
    rw [List.map_cons, fits_cons, fits_cons, fits_map_rot hr hc l (fun K h' => h K (List.mem_cons_of_mem _ h'))]
    classical
    congr 1
    by_cases h1 : Fit (turn n r c) K
    · rw [ite_eq_left h1, ite_eq_left ((fit_rot hr (h K (List.mem_cons_self ..)) hc).mpr h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 ((fit_rot hr (h K (List.mem_cons_self ..)) hc).mp h2))]

theorem fits_turns {n : ℕ} {c : ℕ → ℕ} (hc : ∀ u, c u < 5) {l : List ℕ} (hl : ∀ K ∈ l, K < 2 ^ (25 * n)) :
    ∀ k ≤ n, fits c (turns n k l) = ∑ r ∈ range k, fits (turn n r c) l
  | 0, _ => rfl
  | k + 1, hk => by
    rw [turns_succ, fits_append, fits_map_rot (by omega) hc l hl, fits_turns hc hl k (by omega), sum_range_succ, Nat.add_comm]
end FCT.Wheel

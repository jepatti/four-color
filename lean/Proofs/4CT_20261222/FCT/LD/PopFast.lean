module

public import FCT.LD.Pop
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A fast popcount for the kernel

`pc8` adds the bits of a 248-bit block in parallel: bits into pairs, pairs into nibbles, nibbles into
bytes, and the bytes by a remainder modulo 255. `popF` runs it block by block. `popF_eq` says it is
the specification popcount `pcS`.
-/
namespace FCT.LD

/-- one round of parallel addition: fields of width `s`, mask `m` -/
def addF (s m x : ℕ) : ℕ := Nat.add (Nat.land x m) (Nat.land (Nat.shiftRight x s) m)

/-- the byte `c` repeated `k` times -/
def rep (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => c + 256 * rep c k

/-- popcount of a block of at most 31 bytes -/
def pc8 (x : ℕ) : ℕ := Nat.mod (addF 4
  0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f (addF 2
  0x33333333333333333333333333333333333333333333333333333333333333 (addF 1
  0x55555555555555555555555555555555555555555555555555555555555555 x))) 255

/-- popcount of at most `31 * k` bytes -/
def popF : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => bif Nat.beq x 0 then 0 else
      Nat.add (pc8 (Nat.mod x 0x100000000000000000000000000000000000000000000000000000000000000))
        (popF k (Nat.div x 0x100000000000000000000000000000000000000000000000000000000000000))

theorem and_split (x y : ℕ) : x &&& y = (x % 256 &&& y % 256) + 256 * (x / 256 &&& y / 256) := by
  have h1 := @Nat.and_mod_two_pow x y 8
  have h2 := @Nat.and_div_two_pow x y 8
  norm_num at h1 h2
  rw [← h1, ← h2]; omega

theorem and_low {x y k : ℕ} (h : y < 2 ^ k) : x &&& y = (x % 2 ^ k) &&& y := by
  have h1 := @Nat.and_mod_two_pow x y k
  rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right h)] at h1
  exact h1

theorem addF_split {s c M : ℕ} (x : ℕ) (hs : s ≤ 8) (hc : c < 2 ^ (8 - s)) :
    addF s (c + 256 * M) x = addF s c (x % 256) + 256 * addF s M (x / 256) := by
  have hc' : c < 256 := lt_of_lt_of_le hc (by
    calc 2 ^ (8 - s) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 256 := by norm_num)
  show (x &&& (c + 256 * M)) + ((x >>> s) &&& (c + 256 * M)) =
    ((x % 256 &&& c) + ((x % 256) >>> s &&& c)) + 256 * ((x / 256 &&& M) + ((x / 256) >>> s &&& M))
  have m1 : (c + 256 * M) % 256 = c := by omega
  have m2 : (c + 256 * M) / 256 = M := by omega
  rw [and_split x, and_split (x >>> s), m1, m2]
  have e1 : (x >>> s) / 256 = (x / 256) >>> s := by
    simp only [Nat.shiftRight_eq_div_pow]; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  have e2 : (x >>> s) % 256 &&& c = (x % 256) >>> s &&& c := by
    rw [and_low hc, and_low (x := (x % 256) >>> s) hc]
    congr 1
    simp only [Nat.shiftRight_eq_div_pow]
    have h8 : (256 : ℕ) = 2 ^ s * 2 ^ (8 - s) := by rw [← pow_add, show s + (8 - s) = 8 by omega]; norm_num
    rw [h8, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Dvd.intro_left _ rfl), Nat.mod_mod]
  rw [e1, e2]; ring

/-- the three rounds on `k` bytes -/
def bytes (k x : ℕ) : ℕ := addF 4 (rep 0x0f k) (addF 2 (rep 0x33 k) (addF 1 (rep 0x55 k) x))

theorem byte_ok : ∀ l < 256, addF 4 0x0f (addF 2 0x33 (addF 1 0x55 l)) = pcK 8 l ∧
    addF 1 0x55 l < 256 ∧ addF 2 0x33 (addF 1 0x55 l) < 256 := by decide +kernel

theorem bytes_succ (k x : ℕ) : bytes (k + 1) x = pcS (x % 256) + 256 * bytes k (x / 256) := by
  obtain ⟨h1, h2, h3⟩ := byte_ok (x % 256) (Nat.mod_lt _ (by norm_num))
  rw [pcK_eq _ _ (pcS_lt_pow 8 _ (by have := Nat.mod_lt x (show 0 < 256 by norm_num); norm_num; exact this))] at h1
  show addF 4 (0x0f + 256 * rep 0x0f k) (addF 2 (0x33 + 256 * rep 0x33 k) (addF 1 (0x55 + 256 * rep 0x55 k) x)) =
    _ + 256 * addF 4 _ (addF 2 _ (addF 1 _ _))
  rw [addF_split x (by norm_num) (by norm_num), addF_split _ (by norm_num) (by norm_num),
    addF_split _ (by norm_num) (by norm_num)]
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3,
    Nat.add_mul_div_left _ _ (show 0 < 256 by norm_num), Nat.div_eq_of_lt h2, Nat.div_eq_of_lt h3, zero_add, h1]

theorem pcS_pow_split : ∀ (k x : ℕ), pcS x = pcS (x % 2 ^ k) + pcS (x / 2 ^ k)
  | 0, x => by simp [Nat.mod_one, pcS_zero]
  | k + 1, x => by
    rw [pcS_step x, pcS_step (x % 2 ^ (k + 1)), pcS_pow_split k (x / 2)]
    have a : x % 2 ^ (k + 1) % 2 = x % 2 := Nat.mod_mod_of_dvd _ (Dvd.intro_left (2 ^ k) (by ring))
    have b : x % 2 ^ (k + 1) / 2 = x / 2 % 2 ^ k := by
      rw [pow_succ, mul_comm, Nat.mod_mul_right_div_self]
    have c : x / 2 / 2 ^ k = x / 2 ^ (k + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [a, b, c]; ring

theorem bytes_mod : ∀ (k x : ℕ), x < 256 ^ k → bytes k x % 255 = pcS x % 255
  | 0, x, h => by simp at h; subst h; simp [bytes, rep, addF, pcS_zero]
  | k + 1, x, h => by
    have ih := bytes_mod k (x / 256) (by rw [pow_succ] at h; omega)
    have h2 := pcS_pow_split 8 x
    norm_num at h2
    rw [bytes_succ, h2]; omega

theorem pc8_eq {x : ℕ} (h : x < 2 ^ 248) : pc8 x = pcS x := by
  have h1 := bytes_mod 31 x (by norm_num; norm_num at h; exact h)
  have h2 := pcS_lt_pow 248 x h
  have : pc8 x = bytes 31 x % 255 := by
    unfold pc8 bytes
    rw [show rep 0x0f 31 = 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f by decide +kernel,
      show rep 0x33 31 = 0x33333333333333333333333333333333333333333333333333333333333333 by decide +kernel,
      show rep 0x55 31 = 0x55555555555555555555555555555555555555555555555555555555555555 by decide +kernel]
    rfl
  rw [this, h1, Nat.mod_eq_of_lt (by omega)]

theorem popF_eq : ∀ (k x : ℕ), x < 2 ^ (248 * k) → popF k x = pcS x
  | 0, x, h => by simp at h; subst h; simp [popF, pcS_zero]
  | k + 1, x, h => by
    simp only [popF]
    by_cases hx : x = 0
    · subst hx; simp [pcS_zero]
    have hb : Nat.beq x 0 = false := by cases h' : Nat.beq x 0 <;> simp_all [Nat.beq_eq]
    rw [hb, pcS_pow_split 248 x]
    have e : (0x100000000000000000000000000000000000000000000000000000000000000 : ℕ) = 2 ^ 248 := by norm_num
    rw [e]
    show pc8 (x % 2 ^ 248) + popF k (x / 2 ^ 248) = _
    rw [pc8_eq (Nat.mod_lt _ (by positivity)), popF_eq k _ (by
      apply Nat.div_lt_of_lt_mul; rw [← pow_add]; convert h using 2; ring)]
end FCT.LD

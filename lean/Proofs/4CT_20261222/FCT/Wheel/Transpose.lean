module

public import FCT.Bulk.Bits
public import FCT.LD.Build

@[expose] public section

/-!
# Transposing a 256 × 256 bit matrix

A list of patterns, each a number of at most 256 bits, is read as the rows of a bit matrix
(`pack`). Eight delta swaps transpose it (`transpose_spec`), so `row` reads off, for each
position, the set of patterns with that bit (`row_eq`). The swap network is checked on sixteen
numbers, the bits of the index.
-/
set_option maxRecDepth 100000
namespace FCT.Wheel
open FCT.Bulk FCT.LD

/-- the bits `r * 256 + c` with bit `i` of `r` clear and bit `i` of `c` set -/
meta def maskBits (i : ℕ) : ℕ :=
  let line := (List.range 256).foldl (fun m c => if c.testBit i then m ||| 1 <<< c else m) 0
  (List.range 256).foldl (fun m r => if r.testBit i then m else m ||| line <<< (256 * r)) 0

/-- `swap_mask% i` is `maskBits i`, written out as a number during the build -/
macro "swap_mask% " i:num : term => return Lean.Syntax.mkNumLit (toString (maskBits i.getNat))

/-- the eight swaps: how far, and which bits -/
def swapMask : List (ℕ × ℕ) := [(255, swap_mask% 0), (510, swap_mask% 1), (1020, swap_mask% 2), (2040, swap_mask% 3),
  (4080, swap_mask% 4), (8160, swap_mask% 5), (16320, swap_mask% 6), (32640, swap_mask% 7)]

/-- transpose a 256 × 256 bit matrix -/
def transpose (x : ℕ) : ℕ := net swapMask x

/-- the numbers `i < 2^m` whose bit `k` is set, as a mask -/
def probe (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => bif Nat.beq k m then (2 ^ 2 ^ m - 1) <<< 2 ^ m else probe k m ||| (probe k m <<< 2 ^ m)

theorem probe_testBit (k : ℕ) : ∀ m, k < m → ∀ i, (probe k m).testBit i = (decide (i < 2 ^ m) && i.testBit k)
  | 0, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, h, i => by
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    simp only [probe]
    by_cases hk : k = m
    · subst hk
      rw [show Nat.beq k k = true from Nat.beq_refl k, Bool.cond_true, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases a : 2 ^ k ≤ i
      · by_cases b : i < 2 ^ (k + 1)
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le a
          have hj : j < 2 ^ k := by omega
          have e : (2 ^ k + j).testBit k = true := by
            rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]; rfl
          rw [e]; simp <;> omega
        · have : ¬ i - 2 ^ k < 2 ^ k := by omega
          simp [a, b, this]
      · have hj : i < 2 ^ k := by omega
        simp [a, Nat.testBit_lt_two_pow hj]
    · have hb : Nat.beq k m = false := by cases h' : Nat.beq k m <;> simp_all [Nat.beq_eq]
      have ih := probe_testBit k m (by omega)
      rw [hb, Bool.cond_false, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
      by_cases a : 2 ^ m ≤ i
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le a
        have e : (2 ^ m + j).testBit k = j.testBit k := Nat.testBit_two_pow_add_gt (by omega) j
        have : (2 ^ m + j < 2 ^ (m + 1)) = (j < 2 ^ m) := by rw [h2]; simp
        simp only [e, this]; simp
      · have : i < 2 ^ (m + 1) := by omega
        have a' : i < 2 ^ m := by omega
        simp [this, a']

/-- the number with the bits below `k` set -/
def ones (k : ℕ) : ℕ := Nat.sub (2 ^ k) 1

theorem ones_testBit (k i : ℕ) : (ones k).testBit i = decide (i < k) := Nat.testBit_two_pow_sub_one k i

theorem swapMask_wf : NetWF swapMask := by
  simp only [swapMask, NetWF, WF, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem probes : (List.range 16).all (fun k => Nat.beq (transpose (probe k 16)) (probe ((k + 8) % 16) 16)) = true := by decide +kernel

theorem ones_fixed : ∃ X, transpose X = X ∧ ∀ j, X.testBit j = decide (j < 65536) := by
  have h : Nat.beq (transpose (ones 65536)) (ones 65536) = true := by decide +kernel
  exact ⟨_, Nat.eq_of_beq_eq_true h, ones_testBit _⟩

theorem netIdx_lt {X i : ℕ} (h2 : transpose X = X) (hX : ∀ j, X.testBit j = decide (j < 65536)) (hi : i < 65536) :
    netIdx swapMask i < 65536 := by
  have := testBit_net swapMask swapMask_wf X i
  rw [show net swapMask X = X from h2, hX, hX] at this
  simpa [hi] using this.symm

theorem netIdx_eq {i : ℕ} (hi : i < 65536) : netIdx swapMask i = i / 256 + 256 * (i % 256) := by
  have hp := probes
  simp only [List.all_eq_true, List.mem_range, Nat.beq_eq] at hp
  have h1 := hp
  obtain ⟨X, h2, hX⟩ := ones_fixed
  have hlt : netIdx swapMask i < 65536 := netIdx_lt h2 hX hi
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 16
  · have h := testBit_net swapMask swapMask_wf (probe k 16) i
    rw [show net swapMask (probe k 16) = probe ((k + 8) % 16) 16 from h1 k hk,
      probe_testBit _ _ (Nat.mod_lt _ (by norm_num)), probe_testBit _ _ hk] at h
    have e16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
    rw [e16] at h
    simp only [hi, hlt, decide_true, Bool.true_and] at h
    rw [← h]
    have hd : i / 256 < 2 ^ 8 := by norm_num; omega
    rw [show i / 256 + 256 * (i % 256) = 2 ^ 8 * (i % 256) + i / 256 by norm_num; ring]
    rw [Nat.testBit_two_pow_mul_add _ hd]
    by_cases h8 : k < 8
    · rw [ite_eq_left h8, Nat.mod_eq_of_lt (by omega), show i / 256 = i / 2 ^ 8 by norm_num, Nat.testBit_div_two_pow, Nat.add_comm]
    · rw [ite_eq_right h8, show i % 256 = i % 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow, show (k + 8) % 16 = k - 8 by omega]
      simp; omega
  · have hb : i / 256 + 256 * (i % 256) < 65536 := by omega
    have p : 65536 ≤ 2 ^ k := by
      calc 65536 = 2 ^ 16 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem transpose_spec (x : ℕ) {r c : ℕ} (hr : r < 256) (hc : c < 256) :
    (transpose x).testBit (256 * r + c) = x.testBit (256 * c + r) := by
  unfold transpose
  rw [testBit_net _ swapMask_wf, netIdx_eq (by omega)]
  congr 1; omega

/-- the rows of a matrix, each at most 256 bits, in one number -/
def pack (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun K _ r => Nat.lor K (Nat.shiftLeft r 256)) l

theorem pack_testBit : ∀ (l : List ℕ), (∀ K ∈ l, K < 2 ^ 256) → ∀ (b s : ℕ), s < 256 →
    (pack l).testBit (256 * b + s) = (l.getD b 0).testBit s
  | [], _, b, s, _ => by simp [pack]
  | K :: l, h, b, s, hs => by
    have ih := pack_testBit l (fun K hK => h K (List.mem_cons_of_mem _ hK))
    show (K ||| (pack l <<< 256)).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    rcases b with _ | b
    · have : ¬ 256 ≤ s := by omega
      simp [this]
    · have hK : K.testBit (256 * (b + 1) + s) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (h K (List.mem_cons_self ..)) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have e : 256 * (b + 1) + s - 256 = 256 * b + s := by omega
      have : 256 * (b + 1) + s ≥ 256 := by omega
      rw [hK, e, ih b s hs]; simp [this]

/-- the transposed blocks of at most 256 patterns each -/
def blocks : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | f + 1, l => transpose (pack (l.take 256)) :: bif (l.drop 256).isEmpty then [] else blocks f (l.drop 256)

/-- the set of patterns with bit `s` -/
def row (B : List ℕ) (s : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun T _ r => Nat.lor (Nat.mod (Nat.shiftRight T (Nat.mul 256 s)) (2 ^ 256)) (Nat.shiftLeft r 256)) B

theorem row_testBit {s : ℕ} (hs : s < 256) : ∀ (f : ℕ) (l : List ℕ), l.length ≤ 256 * f → (∀ K ∈ l, K < 2 ^ 256) →
    ∀ b, (row (blocks f l) s).testBit b = (l.getD b 0).testBit s
  | 0, l, hl, _, b => by
    have : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst this; simp [blocks, row]
  | f + 1, l, hl, h, b => by
    have key : ∀ B : List ℕ, (∀ b, (row B s).testBit b = ((l.drop 256).getD b 0).testBit s) →
        (row (transpose (pack (l.take 256)) :: B) s).testBit b = (l.getD b 0).testBit s := by
      intro B hB
      show ((transpose (pack (l.take 256)) >>> (256 * s) % 2 ^ 256) ||| (row B s <<< 256)).testBit b = _
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, hB]
      by_cases hb : b < 256
      · have : ¬ 256 ≤ b := by omega
        rw [transpose_spec _ hs hb, pack_testBit _ (fun K hK => h K (List.mem_of_mem_take hK)) _ _ hs]
        simp [hb, this, List.getD_eq_getElem?_getD]
      · have h1 : 256 ≤ b := by omega
        simp only [hb, decide_false, Bool.false_and, Bool.false_or, ge_iff_le, h1, decide_true, Bool.true_and,
          List.getD_eq_getElem?_getD, List.getElem?_drop]
        rw [show 256 + (b - 256) = b by omega]
    simp only [blocks]
    cases hd : (l.drop 256).isEmpty
    · exact key _ (row_testBit hs f _ (by rw [List.length_drop]; omega) (fun K hK => h K (List.mem_of_mem_drop hK)))
    · refine key [] (fun b => ?_)
      rw [List.isEmpty_iff.mp hd]; simp [row]

end FCT.Wheel

module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.Use
public import FCT.Bulk.Core

@[expose] public section

/-!
# Bit-level facts for the bulk checker

`dswap` with a well-formed mask is a bit permutation (`testBit_dswap`), networks of them are bit
permutations with an explicit index map (`testBit_net`), and the reversed network undoes the
network. `rep` and `plane` have the expected bits.
-/

namespace FCT.Bulk

open Nat

/-- A mask is well formed for shift `d` when no bit `i` and bit `i + d` are both set. -/
def WF (d M : ℕ) : Prop := Nat.land M (M <<< d) = 0

theorem wf_spec {d M : ℕ} (h : WF d M) (i : ℕ) (hi : M.testBit i) : M.testBit (i + d) = false := by
  have h1 : (Nat.land M (M <<< d)).testBit (i + d) = false := by rw [h]; simp
  change (M &&& (M <<< d)).testBit (i + d) = false at h1
  rw [Nat.testBit_and, Nat.testBit_shiftLeft] at h1
  simpa [hi] using h1

/-- Index map of one delta swap. -/
def dsIdx (d M i : ℕ) : ℕ :=
  if M.testBit i then i + d else if d ≤ i ∧ M.testBit (i - d) then i - d else i

theorem testBit_dswap {d M : ℕ} (h : WF d M) (S i : ℕ) :
    (dswap S d M).testBit i = S.testBit (dsIdx d M i) := by
  unfold dswap dsIdx
  change ((S ^^^ ((S >>> d ^^^ S) &&& M)) ^^^ (((S >>> d ^^^ S) &&& M) <<< d)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hM : M.testBit i
  · have h2 : ¬ (d ≤ i ∧ M.testBit (i - d) = true) := by
      rintro ⟨hd, hm⟩
      have := wf_spec h (i - d) hm
      rw [Nat.sub_add_cancel hd, hM] at this
      exact absurd this (by simp)
    have h3 : (decide (i ≥ d) && ((S.testBit (d + (i - d)) ^^ S.testBit (i - d)) &&
        M.testBit (i - d))) = false := by
      by_cases hd : d ≤ i
      · have : M.testBit (i - d) = false := by
          by_contra hc; exact h2 ⟨hd, by simpa using hc⟩
        simp [this]
      · simp [hd]
    rw [h3, ite_eq_left hM, hM, Nat.add_comm d i]
    cases S.testBit i <;> cases S.testBit (i + d) <;> rfl
  · rw [ite_eq_right hM]
    simp only [Bool.not_eq_true] at hM
    simp only [hM, Bool.and_false, Bool.xor_false]
    by_cases h2 : d ≤ i ∧ M.testBit (i - d) = true
    · rw [ite_eq_left h2]
      obtain ⟨hd, hm⟩ := h2
      rw [hm, Nat.add_sub_cancel' hd]
      simp only [ge_iff_le, hd, decide_true, Bool.and_true, Bool.true_and]
      cases S.testBit i <;> cases S.testBit (i - d) <;> rfl
    · rw [ite_eq_right h2]
      have : (decide (i ≥ d) && ((S.testBit (d + (i - d)) ^^ S.testBit (i - d)) &&
          M.testBit (i - d))) = false := by
        by_cases hd : d ≤ i
        · have : M.testBit (i - d) = false := by
            by_contra hc; exact h2 ⟨hd, by simpa using hc⟩
          simp [this]
        · simp [hd]
      rw [this, Bool.xor_false]

theorem dsIdx_dsIdx {d M : ℕ} (h : WF d M) (i : ℕ) : dsIdx d M (dsIdx d M i) = i := by
  unfold dsIdx
  by_cases hM : M.testBit i
  · have h1 := wf_spec h i hM
    simp [hM, h1]
  · by_cases h2 : d ≤ i ∧ M.testBit (i - d) = true
    · obtain ⟨hd, hm⟩ := h2
      simp [hM, hd, hm, Nat.sub_add_cancel hd]
    · simp only [hM, Bool.false_eq_true, ite_false, h2]

theorem dswap_dswap {d M : ℕ} (h : WF d M) (S : ℕ) : dswap (dswap S d M) d M = S := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_dswap h, testBit_dswap h, dsIdx_dsIdx h]

/-! ### Networks -/

def NetWF : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: t => WF p.1 p.2 ∧ NetWF t

/-- Index map of a network (`net (p :: t) S = net t (dswap S p)`). -/
def netIdx : List (ℕ × ℕ) → ℕ → ℕ
  | [], i => i
  | p :: t, i => dsIdx p.1 p.2 (netIdx t i)

theorem testBit_net : ∀ (B : List (ℕ × ℕ)), NetWF B → ∀ S i,
    (net B S).testBit i = S.testBit (netIdx B i)
  | [], _, S, i => rfl
  | p :: t, h, S, i => by
    simp only [net, netIdx]
    rw [testBit_net t h.2, testBit_dswap h.1]

theorem net_append : ∀ (B C : List (ℕ × ℕ)) (S : ℕ), net (B ++ C) S = net C (net B S)
  | [], _C, _S => rfl
  | _p :: t, C, _S => net_append t C _

theorem netWF_append : ∀ (B C : List (ℕ × ℕ)), NetWF B → NetWF C → NetWF (B ++ C)
  | [], _, _, hC => hC
  | _ :: t, C, hB, hC => ⟨hB.1, netWF_append t C hB.2 hC⟩

theorem netWF_reverse : ∀ (B : List (ℕ × ℕ)), NetWF B → NetWF B.reverse
  | [], _ => trivial
  | p :: t, h => by
    rw [List.reverse_cons]; exact netWF_append _ _ (netWF_reverse t h.2) ⟨h.1, trivial⟩

theorem net_reverse_net : ∀ (B : List (ℕ × ℕ)), NetWF B → ∀ S, net B.reverse (net B S) = S
  | [], _, S => rfl
  | p :: t, h, S => by
    rw [List.reverse_cons, net_append]
    simp only [net]
    rw [net_reverse_net t h.2, dswap_dswap h.1]

theorem net_net_reverse (B : List (ℕ × ℕ)) (h : NetWF B) (S : ℕ) : net B (net B.reverse S) = S := by
  have := net_reverse_net B.reverse (netWF_reverse B h) S
  rwa [List.reverse_reverse] at this

/-- Index maps from set identities: a bit permutation is determined by its index map. -/
theorem idx_of_perm {F : ℕ → ℕ} {f g : ℕ → ℕ} (hf : ∀ S i, (F S).testBit i = S.testBit (f i))
    (hg : ∀ S i, (F S).testBit i = S.testBit (g i)) (i : ℕ) : f i = g i := by
  have := (hf (2 ^ f i) i).symm.trans (hg (2 ^ f i) i)
  simp only [Nat.testBit_two_pow_self, Nat.testBit_two_pow] at this
  exact of_decide_eq_true this.symm

theorem netIdx_rev (B : List (ℕ × ℕ)) (h : NetWF B) (i : ℕ) :
    netIdx B.reverse (netIdx B i) = i := by
  have h1 : ∀ S j, (net B (net B.reverse S)).testBit j = S.testBit j := by
    intro S j; rw [net_net_reverse B h]
  have h2 : ∀ S j, (net B (net B.reverse S)).testBit j =
      S.testBit (netIdx B.reverse (netIdx B j)) := by
    intro S j; rw [testBit_net B h, testBit_net _ (netWF_reverse B h)]
  exact idx_of_perm (F := fun S => net B (net B.reverse S)) h2 h1 i

theorem netIdx_rev' (B : List (ℕ × ℕ)) (h : NetWF B) (i : ℕ) :
    netIdx B (netIdx B.reverse i) = i := by
  have := netIdx_rev B.reverse (netWF_reverse B h) i
  rwa [List.reverse_reverse] at this

/-! ### Bit sets: `ones`, `rep`, `plane` -/

theorem testBit_ones (w i : ℕ) : (ones w).testBit i = decide (i < w) := by
  unfold ones
  show ((1 <<< w) - 1).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem lt_of_testBit_lt {x p i : ℕ} (hx : x < 2 ^ p) (h : x.testBit i = true) : i < p := by
  by_contra hc
  rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
    (by omega : p ≤ i)))] at h
  exact absurd h (by simp)

theorem testBit_repF (x p : ℕ) (hx : x < 2 ^ p) :
    ∀ f r, r < 2 ^ f → ∀ i, (repF x p f r).testBit i = (decide (i < p * r) && x.testBit (i % p))
  | 0, r, hr, i => by
    have : r = 0 := by simpa using hr
    subst this; simp [repF]
  | f + 1, r, hr, i => by
    unfold repF
    by_cases h0 : r = 0
    · subst h0; simp
    rw [ite_eq_right h0]
    have hr2 : r / 2 < 2 ^ f := by rw [pow_succ] at hr; omega
    have ih := testBit_repF x p hx f (r / 2) hr2
    set a := r / 2 with ha
    have hhh : ∀ j, (Nat.lor (repF x p f a) (Nat.shiftLeft (repF x p f a) (p * a))).testBit j =
        (decide (j < p * (2 * a)) && x.testBit (j % p)) := by
      intro j
      change ((repF x p f a) ||| ((repF x p f a) <<< (p * a))).testBit j = _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih]
      by_cases hj : j < p * a
      · have : j < p * (2 * a) := by nlinarith
        simp [hj, this]
      · have hj' : p * a ≤ j := by omega
        have hmod : (j - p * a) % p = j % p := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj'
          rw [Nat.add_sub_cancel_left, Nat.mul_comm, Nat.mul_add_mod_self_right]
        simp only [hj, decide_false, Bool.false_and, ge_iff_le, hj', decide_true, Bool.true_and,
          Bool.false_or, hmod]
        congr 1
        have e : p * (2 * a) = 2 * (p * a) := by ring
        apply decide_eq_decide.mpr; omega
    by_cases hodd : r % 2 = 1
    · rw [ite_eq_left hodd]
      change ((Nat.lor (repF x p f a) (Nat.shiftLeft (repF x p f a) (p * a))) <<< p ||| x).testBit i = _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, hhh]
      have hr' : r = 2 * a + 1 := by omega
      by_cases hip : i < p
      · have : i < p * r := by
          have e2 : p * r = 2 * (p * a) + p := by rw [hr']; ring
          omega
        simp [hip, this, Nat.mod_eq_of_lt hip]
      · have hxi : x.testBit i = false := by
          by_contra hc; exact hip (lt_of_testBit_lt hx (by simpa using hc))
        have hmod : (i - p) % p = i % p := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hip)
          rw [Nat.add_sub_cancel_left, Nat.add_mod_left]
        simp only [ge_iff_le, not_lt.mp hip, decide_true, Bool.true_and, hxi, Bool.or_false, hmod]
        congr 1
        have e : p * (2 * a) = 2 * (p * a) := by ring
        have e2 : p * r = 2 * (p * a) + p := by rw [hr']; ring
        apply decide_eq_decide.mpr; omega
    · rw [ite_eq_right hodd]
      have hr' : r = 2 * a := by omega
      rw [hhh, hr']

theorem testBit_rep (x p r : ℕ) (hx : x < 2 ^ p) (hr : r < 2 ^ 64) (i : ℕ) :
    (rep x p r).testBit i = (decide (i < p * r) && x.testBit (i % p)) :=
  testBit_repF x p hx 64 r hr i

end FCT.Bulk

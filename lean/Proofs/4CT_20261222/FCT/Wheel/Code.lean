module

public import FCT.Cap.Tree

@[expose] public section

/-!
# Patterns as sets of excluded classes

At a hub of degree `n` the letters are the spokes `1 … n`, then the `4n` hats and fans. The size
classes are 5, 6, 7, 8 and 9+. `code i P` packs, for every letter after the first `i`, the five bits
"class `c` is excluded by `P`". Fixing the next spoke means testing one of the lowest five bits and
shifting them out (`code_succ`).
-/
namespace FCT.Wheel
open FCT.LD FCT.Cap FCT.Map

/-- class `c` is excluded by the constraint `k` -/
def exb (k : ℕ × ℕ × ℕ) (c : ℕ) : Bool := !(Nat.ble k.2.1 (Nat.add 5 c) && Nat.ble (Nat.add 5 c) k.2.2)

/-- the five class bits of a constraint -/
def ex (k : ℕ × ℕ × ℕ) : ℕ :=
  Nat.lor (bif exb k 0 then 1 else 0) (Nat.lor (bif exb k 1 then 2 else 0) (Nat.lor (bif exb k 2 then 4 else 0)
    (Nat.lor (bif exb k 3 then 8 else 0) (bif exb k 4 then 16 else 0))))

theorem ex_testBit (k : ℕ × ℕ × ℕ) (c : ℕ) : (ex k).testBit c = (decide (c < 5) && exb k c) := by
  have h : ∀ a0 a1 a2 a3 a4 : Bool, ∀ c < 5, (Nat.lor (bif a0 then 1 else 0) (Nat.lor (bif a1 then 2 else 0)
      (Nat.lor (bif a2 then 4 else 0) (Nat.lor (bif a3 then 8 else 0) (bif a4 then 16 else 0))))).testBit c =
      [a0, a1, a2, a3, a4].getD c false := by decide
  have h' : ∀ a0 a1 a2 a3 a4 : Bool, (Nat.lor (bif a0 then 1 else 0) (Nat.lor (bif a1 then 2 else 0)
      (Nat.lor (bif a2 then 4 else 0) (Nat.lor (bif a3 then 8 else 0) (bif a4 then 16 else 0))))) < 2 ^ 5 := by decide
  by_cases hc : c < 5
  · unfold ex
    rw [h _ _ _ _ _ c hc]
    interval_cases c <;> simp
  · have h5 : ex k < 2 ^ 5 := h' _ _ _ _ _
    have h6 : 2 ^ 5 ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h5 h6)]
    simp [hc]

/-- the code of a pattern after `i` letters are fixed -/
def code (i : ℕ) (P : Pat) : ℕ :=
  P.2.foldr (fun k r => bif Nat.ble k.1 i then r else Nat.lor (Nat.shiftLeft (ex k) (Nat.mul 5 (Nat.sub (Nat.sub k.1 1) i))) r) 0

theorem code_testBit (i : ℕ) (P : Pat) (u c : ℕ) (hc : c < 5) :
    (code i P).testBit (5 * u + c) = P.2.any (fun k => k.1 == 1 + i + u && exb k c) := by
  unfold code
  induction P.2 with
  | nil => simp
  | cons k ks ih =>
    rw [List.foldr_cons, List.any_cons, ← ih]
    cases h : Nat.ble k.1 i
    · have hk : i < k.1 := by
        by_contra h'; rw [Nat.ble_eq.mpr (by omega)] at h; simp at h
      simp only [Bool.cond_false]
      show ((ex k <<< (5 * (k.1 - 1 - i))) ||| _).testBit _ = _
      rw [Nat.testBit_or, Nat.testBit_shiftLeft, ex_testBit]
      congr 1
      by_cases hu : k.1 = 1 + i + u
      · have e1 : k.1 - 1 - i = u := by omega
        rw [e1]; simp [hu, hc]
      · have : (k.1 == 1 + i + u) = false := by simpa using hu
        rw [this, Bool.false_and]
        by_cases h1 : 5 * (k.1 - 1 - i) ≤ 5 * u + c
        · have : ¬ 5 * u + c - 5 * (k.1 - 1 - i) < 5 := by omega
          simp [this]
        · simp [h1]
    · have hk : k.1 ≤ i := Nat.ble_eq.mp h
      have : (k.1 == 1 + i + u) = false := by simp; omega
      simp [this]

/-- a constraint this encoding represents exactly: the hub degree itself, or a union of classes at a letter -/
def goodC (n : ℕ) (k : ℕ × ℕ × ℕ) : Bool :=
  (Nat.beq k.1 0 && Nat.ble k.2.1 n && Nat.ble n k.2.2) ||
  (Nat.ble 1 k.1 && Nat.ble k.1 (Nat.mul 5 n) && Nat.ble k.2.1 9 && (Nat.ble k.2.2 8 || Nat.ble 12 k.2.2))

def goodP (n : ℕ) (P : Pat) : Bool := P.2.all (goodC n)

/-- class of a letter value -/
def cl (d : ℕ) : ℕ := min (d - 5) 4

theorem goodC_spec {n : ℕ} {k : ℕ × ℕ × ℕ} (h : goodC n k = true) :
    (k.1 = 0 ∧ k.2.1 ≤ n ∧ n ≤ k.2.2) ∨ (1 ≤ k.1 ∧ k.1 ≤ 5 * n ∧ k.2.1 ≤ 9 ∧ (k.2.2 ≤ 8 ∨ 12 ≤ k.2.2)) := by
  simp only [goodC, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.mul_eq] at h
  tauto

theorem exb_cl {n : ℕ} {k : ℕ × ℕ × ℕ} (h : goodC n k = true) (h0 : 1 ≤ k.1) {x : ℕ} (h5 : 5 ≤ x) (h12 : x ≤ 12) :
    exb k (cl x) = !(decide (k.2.1 ≤ x) && decide (x ≤ k.2.2)) := by
  have hg := goodC_spec h
  unfold exb cl
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Nat.ble_eq, decide_eq_true_eq, Nat.add_eq]
  omega

end FCT.Wheel

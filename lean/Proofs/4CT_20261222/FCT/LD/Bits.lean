module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

/-!
# Bit masks and popcount for the word checker

`pcS` is the specification popcount, `pcK` the kernel-friendly one (clear the lowest bit, with fuel).
`maskOf f N` is the mask of the indices `i < N` with `f i`.
-/

namespace FCT.LD

def pcS (x : Nat) : Nat := if h : x = 0 then 0 else x % 2 + pcS (x / 2)
decreasing_by omega

theorem pcS_zero : pcS 0 = 0 := by rw [pcS]; simp

theorem pcS_step (x : Nat) : pcS x = x % 2 + pcS (x / 2) := by
  by_cases h : x = 0
  · subst h; simp [pcS_zero]
  · rw [pcS]; simp [h]

/-- Kernel popcount: clear the lowest set bit, `k` rounds of fuel. -/
def pcK : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => bif Nat.beq x 0 then 0 else Nat.succ (pcK k (Nat.land x (Nat.sub x 1)))

theorem and_mod2 (a b : Nat) : (a &&& b) % 2 = a % 2 &&& b % 2 := by
  have := @Nat.and_mod_two_pow a b 1; simpa using this

theorem pcS_land_pred : ∀ x : Nat, 0 < x → pcS (x &&& (x - 1)) + 1 = pcS x := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
    intro hx
    rw [pcS_step (x &&& (x - 1)), pcS_step x, and_mod2, Nat.and_div_two]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · have h1 : (x - 1) % 2 = 1 := by omega
      have h2 : (x - 1) / 2 = x / 2 - 1 := by omega
      rw [h, h1, h2]
      have := ih (x / 2) (by omega) (by omega)
      simp only [Nat.zero_and]; omega
    · have h1 : (x - 1) % 2 = 0 := by omega
      have h2 : (x - 1) / 2 = x / 2 := by omega
      rw [h, h1, h2, Nat.and_self]
      simp only [Nat.and_zero]; omega

theorem pcS_lt_pow : ∀ (k x : Nat), x < 2 ^ k → pcS x ≤ k := by
  intro k
  induction k with
  | zero => intro x hx; simp at hx; subst hx; simp [pcS_zero]
  | succ k ih =>
    intro x hx
    rw [pcS_step]
    have := ih (x / 2) (by rw [pow_succ] at hx; omega)
    omega

theorem pcK_eq : ∀ (k x : Nat), pcS x ≤ k → pcK k x = pcS x := by
  intro k
  induction k with
  | zero => intro x h; simp [pcK]; omega
  | succ k ih =>
    intro x h
    simp only [pcK]
    by_cases hx : x = 0
    · subst hx; simp [pcS_zero]
    · have hb : Nat.beq x 0 = false := by cases h' : Nat.beq x 0 <;> simp_all [Nat.beq_eq]
      rw [hb]
      have := pcS_land_pred x (by omega)
      simp only [Bool.cond_false, Nat.land_eq, Nat.sub_eq]
      rw [ih _ (by omega)]; omega

/-! ### masks -/

/-- popcount below `2^N` = number of set indices. -/
theorem pcS_eq_count : ∀ (N x : Nat), x < 2 ^ N →
    pcS x = ((Finset.range N).filter (fun i => x.testBit i = true)).card := by
  intro N
  induction N with
  | zero => intro x hx; simp at hx; subst hx; simp [pcS_zero]
  | succ N ih =>
    intro x hx
    rw [pcS_step, ih (x / 2) (by rw [pow_succ] at hx; omega), Finset.range_add_one', Finset.filter_insert]
    have hmap : ((Finset.range N).map ⟨fun i => i + 1, fun i j h => by simpa using h⟩).filter
        (fun i => x.testBit i = true) =
        ((Finset.range N).filter (fun i => (x / 2).testBit i = true)).map ⟨fun i => i + 1, fun i j h => by simpa using h⟩ := by
      rw [Finset.filter_map]; congr 1; ext i; simp [Function.comp, Nat.testBit_div_two]; intro _; rfl
    rw [hmap]
    have h0 : x.testBit 0 = decide (x % 2 = 1) := by rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [ite_eq_right (by rw [h0, h]; simp), Finset.card_map]; omega
    · rw [ite_eq_left (by rw [h0, h]; simp), Finset.card_insert_of_notMem (by simp), Finset.card_map]; omega

end FCT.LD

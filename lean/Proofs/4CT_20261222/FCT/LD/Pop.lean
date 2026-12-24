module

public import FCT.LD.Bits

@[expose] public section

/-! Spec popcount `pcS` and the facts the search needs; `PopOK` then follows from "the fast popcount equals `pcS` below a bound". -/
namespace FCT.LD
theorem bit_split (a b : Nat) (ha : a < 2) (hb : b < 2) : (a &&& b) + (a ^^^ (a &&& b)) = a := by
  have : a = 0 ∨ a = 1 := by omega
  have : b = 0 ∨ b = 1 := by omega
  rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;> rfl

/-- a mask splits the count -/
theorem pcS_split : ∀ (x m : Nat), pcS (x &&& m) + pcS (x ^^^ (x &&& m)) = pcS x := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ih =>
    intro m
    by_cases h : x = 0
    · subst h; simp [pcS_zero]
    · rw [pcS_step (x &&& m), pcS_step (x ^^^ (x &&& m)), pcS_step x]
      have e1 : (x &&& m) % 2 = x % 2 &&& m % 2 := by
        have := @Nat.and_mod_two_pow x m 1; simpa using this
      have e2 : (x ^^^ (x &&& m)) % 2 = x % 2 ^^^ (x % 2 &&& m % 2) := by
        have := @Nat.xor_mod_two_pow x (x &&& m) 1; simp only [Nat.pow_one] at this; rw [this, e1]
      have e3 := bit_split (x % 2) (m % 2) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
      have e4 := ih (x / 2) (by omega) (m / 2)
      rw [e1, e2, Nat.and_div_two, Nat.xor_div_two, Nat.and_div_two]
      omega

end FCT.LD


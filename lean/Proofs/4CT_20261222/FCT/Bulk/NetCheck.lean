module

public import FCT.Bulk.Bits
public import FCT.Bulk.NetB

@[expose] public section

/-! Boolean check of `NetWF`. -/

namespace FCT.Bulk

theorem netWF_of_b : ∀ B : List (ℕ × ℕ), netWFb B = true → NetWF B
  | [], _ => trivial
  | p :: t, h => by
    simp only [netWFb, Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨h.1, netWF_of_b t h.2⟩

end FCT.Bulk

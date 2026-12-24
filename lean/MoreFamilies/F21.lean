import F21.Member
import F21.Even.All
import F21.Odd.All
import More.Shift

/-!
# The family 21/99/396
-/
open Fam

namespace F21

/-- **The family 21/99/396 is reducible for every hub of 6 or more sides.** -/
theorem reducible {N : ℕ} (hN : 6 ≤ N) : FCT.Map.Reducible (member N) := by
  unfold member
  split_ifs with h1 h2
  · exact six.reducible
  · exact seven.reducible
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 7 := ⟨N - 7, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain rfl | rfl | h3 : n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  · exact Even.small1
  · exact Even.small2
  have e1 : Even.X.s = 1 ∧ Even.P.a + Even.X.s = 1 := by decide +kernel
  have e2 : Odd.X.s = 0 ∧ Odd.P.a + Odd.X.s = 0 := by decide +kernel
  obtain h2 | h2 : n % 2 = 1 ∨ n % 2 = 0 := by omega
  · rw [← Even.same.1]
    exact Even.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)
  · refine Piece.reducible_start (Odd.same.1 ▸ Odd.half.ok) (by decide +kernel) (by omega) ?_
    rw [← Odd.same.1]
    exact Odd.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)

end F21

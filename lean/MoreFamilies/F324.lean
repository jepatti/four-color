import F324.Member
import F324.Even.All
import F324.Odd.All
import More.Shift

/-!
# The family 324/329/405
-/
open Fam

namespace F324

/-- **The family 324/329/405 is reducible for every hub of 5 or more sides.** -/
theorem reducible {N : ℕ} (hN : 5 ≤ N) : FCT.Map.Reducible (member N) := by
  unfold member
  split_ifs with h1 h2
  · exact five.reducible
  · exact six.reducible
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 6 := ⟨N - 6, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain rfl | rfl | h3 : n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  · exact Even.small1
  · exact Even.small2
  have e1 : Even.X.s = 0 ∧ Even.P.a + Even.X.s = 0 := by decide +kernel
  have e2 : Odd.X.s = 1 ∧ Odd.P.a + Odd.X.s = 2 := by decide +kernel
  obtain h2 | h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  · rw [← Even.same.1]
    exact Even.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)
  · refine Piece.reducible_start (Odd.same.1 ▸ Odd.half.ok) (by decide +kernel) (by omega) ?_
    rw [← Odd.same.1]
    exact Odd.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)

end F324

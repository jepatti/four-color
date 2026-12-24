import F51.Member
import F51.Even.All
import F51.Odd.All

/-!
# The family 7/14/51/360
-/
open Fam

namespace F51

/-- **The family 7/14/51/360 is reducible for every hub of 5 or more sides.** -/
theorem reducible {N : ℕ} (hN : 5 ≤ N) : FCT.Map.Reducible (member N) := by
  unfold member
  split_ifs with h1 h2
  · exact five.reducible
  · exact six.reducible
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 6 := ⟨N - 6, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain rfl | rfl | h3 : n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  · exact Odd.small1
  · exact Odd.small2
  have e1 : Odd.X.s = 1 ∧ Odd.P.a + Odd.X.s = 2 := by decide +kernel
  have e2 : Even.X.s = 2 ∧ Even.P.a + Even.X.s = 3 := by decide +kernel
  have e3 : Even.P = Odd.spec.piece := by decide +kernel
  obtain h2 | h2 : n % 2 = 1 ∨ n % 2 = 0 := by omega
  · rw [← Odd.same.1]
    exact Odd.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)
  · rw [← e3]
    exact Even.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)

end F51

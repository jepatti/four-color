import HexTail.Member
import HexTail.Even.All
import HexTail.Odd.All
import Fam.Shift

/-!
# The hexagon tail

A hub with `N` sides whose neighbors, going round, are `N − 4` pentagons, a hexagon and three ring faces; behind the hexagon lie another hexagon and a pentagon.
-/
open Fam

namespace HexTail

/-- the end pieces of the two halves fit together -/
theorem fits : Even.spec.piece.shiftOK Odd.spec.piece (Even.spec.piece.findShift Odd.spec.piece) = true := by decide +kernel

/-- **The hexagon tail is reducible for every hub of 6 or more sides.** -/
theorem reducible {N : ℕ} (hN : 6 ≤ N) : FCT.Map.Reducible (member N) := by
  unfold member
  split_ifs with h1 h2
  · exact six.reducible
  · exact seven.reducible
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 7 := ⟨N - 7, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain rfl | rfl | h : n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  · exact Even.small1
  · exact Even.small2
  have e1 : Even.X.s = 1 ∧ Even.P.a + Even.X.s = 2 := by decide +kernel
  have e2 : Odd.X.s = 1 ∧ Odd.P.a + Odd.X.s = 2 := by decide +kernel
  obtain h2 | h2 : n % 2 = 1 ∨ n % 2 = 0 := by omega
  · rw [← Even.same.1]
    exact Even.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine Piece.reducible_shift (Even.same.1 ▸ Even.half.ok) (Odd.same.1 ▸ Odd.half.ok) fits (by omega) ?_
    rw [← Odd.same.1]
    exact Odd.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)

end HexTail

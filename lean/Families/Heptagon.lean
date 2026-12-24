import Heptagon.Member
import Heptagon.Even.All
import Heptagon.Odd.All
import Fam.Shift

/-!
# The heptagon

A hub with `N` sides whose neighbors, going round, are `N − 4` pentagons, a heptagon and three ring faces.
-/
open Fam

namespace Heptagon

/-- the end pieces of the two halves fit together -/
theorem fits : Odd.spec.piece.shiftOK Even.spec.piece (Odd.spec.piece.findShift Even.spec.piece) = true := by decide +kernel

/-- **The heptagon is reducible for every hub of 5 or more sides.** -/
theorem reducible {N : ℕ} (hN : 5 ≤ N) : FCT.Map.Reducible (member N) := by
  unfold member
  split_ifs with h1 h2
  · exact five.reducible
  · exact six.reducible
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 6 := ⟨N - 6, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain rfl | rfl | h : n = 1 ∨ n = 2 ∨ 3 ≤ n := by omega
  · exact Odd.small1
  · exact Odd.small2
  have e1 : Odd.X.s = 1 ∧ Odd.P.a + Odd.X.s = 2 := by decide +kernel
  have e2 : Even.X.s = 1 ∧ Even.P.a + Even.X.s = 2 := by decide +kernel
  obtain h2 | h2 : n % 2 = 1 ∨ n % 2 = 0 := by omega
  · rw [← Odd.same.1]
    exact Odd.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine Piece.reducible_shift (Odd.same.1 ▸ Odd.half.ok) (Even.same.1 ▸ Even.half.ok) fits (by omega) ?_
    rw [← Even.same.1]
    exact Even.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)

end Heptagon

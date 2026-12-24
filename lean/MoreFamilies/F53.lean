import F53.Member
import F53.Even.All
import F53.Odd.All
import Fam.Shift

/-!
# The family 7/13/53/361
-/
open Fam

namespace F53

/-- the end piece of the odd half with one more pentagon -/
def between : Piece := Spec.piece
  { a := 1, l := 7, moves := [.Y, .H, .R 1, .H, .R 2, .Y, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y], s := 0 }

/-- the end pieces of the two halves fit together: that of the even half has two more pentagons -/
theorem fits : Odd.spec.piece.shiftOK between (Odd.spec.piece.findShift between) = true ∧
    between.shiftOK Even.spec.piece (between.findShift Even.spec.piece) = true := by decide +kernel

/-- **The family 7/13/53/361 is reducible for every hub of 5 or more sides.** -/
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
  have e2 : Even.X.s = 0 ∧ Even.P.a + Even.X.s = 1 := by decide +kernel
  obtain h2 | h2 : n % 2 = 1 ∨ n % 2 = 0 := by omega
  · rw [← Odd.same.1]
    exact Odd.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
    have hb : between.Ok := Piece.ok_of (by decide +kernel)
    refine Piece.reducible_shift (Odd.same.1 ▸ Odd.half.ok) hb fits.1 (by omega) ?_
    refine Piece.reducible_shift hb (Even.same.1 ▸ Even.half.ok) fits.2 (by omega) ?_
    rw [← Even.same.1]
    exact Even.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)

end F53

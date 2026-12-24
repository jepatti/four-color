import Fan2.Member
import Fan2.Even.All
import Fan2.Odd.All

/-!
# The n−2 fan

A hub with `N` sides whose neighbors, going round, are two ring faces and `N − 2` pentagons.
-/
open Fam

namespace Fan2

/-- **The n−2 fan is reducible for every hub of 6 or more sides.** -/
theorem reducible {N : ℕ} (hN : 6 ≤ N) : FCT.Map.Reducible (member N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
  unfold member
  rw [Nat.add_sub_cancel]
  obtain rfl | h : n = 2 ∨ 3 ≤ n := by omega
  · exact Odd.small2
  have eO : Odd.X.s = 1 ∧ Odd.P.a + Odd.X.s = 1 := by decide +kernel
  have eE : Even.X.s = 0 ∧ Even.P.a + Even.X.s = 0 := by decide +kernel
  obtain h2 | h2 : n % 2 = 1 ∨ n % 2 = 0 := by omega
  · rw [← Odd.same.1]
    exact Odd.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)
  · rw [show Odd.spec.piece = Even.spec.piece from rfl, ← Even.same.1]
    exact Even.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)

end Fan2

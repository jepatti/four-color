import Fan3.Member
import Fan3.Even.All
import Fan3.Odd.All
import Fam.Shift

/-!
# The n−3 fan

A hub with `N` sides whose neighbors, going round, are three ring faces and `N − 3` pentagons.
-/
open Fam

namespace Fan3

/-- the end piece with `e` more pentagons at the far end of the run -/
def wide (e : ℕ) : Piece := Piece.ofTris 0 (2 + e) (pieceTris (2 + e) e Odd.spec.moves)

/-- one pentagon after the other goes from the run to the end piece -/
theorem fits : ∀ e < 3, (wide e).ok = true ∧ (wide (e + 1)).ok = true ∧ (wide e).shiftFarOK (wide (e + 1)) ((wide e).findFar (wide (e + 1))) = true := by
  decide +kernel

theorem narrow {e n : ℕ} (he : e < 3) (hn : 1 ≤ n) (h : FCT.Map.Reducible ((wide (e + 1)).conf n)) : FCT.Map.Reducible ((wide e).conf (n + 1)) :=
  Piece.reducible_far (Piece.ok_of (fits e he).1) (Piece.ok_of (fits e he).2.1) (fits e he).2.2 hn h

/-- **The n−3 fan is reducible for every hub of 6 or more sides.** -/
theorem reducible {N : ℕ} (hN : 6 ≤ N) : FCT.Map.Reducible (member N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 5 := ⟨N - 5, by omega⟩
  unfold member
  rw [Nat.add_sub_cancel]
  obtain rfl | rfl | rfl | h : n = 1 ∨ n = 2 ∨ n = 4 ∨ (n = 3 ∨ 5 ≤ n) := by omega
  · exact Even.small1
  · exact Even.small2
  · exact Even.small4
  have e1 : Even.X.s = 1 ∧ Even.P.a + Even.X.s = 1 := by decide +kernel
  have e2 : Odd.X.s = 1 ∧ Odd.P.a + Odd.X.s = 1 := by decide +kernel
  obtain h2 | h2 : n % 2 = 1 ∨ n % 2 = 0 := by omega
  · rw [← Even.same.1]
    exact Even.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 + 1 := ⟨n - 3, by omega⟩
    have w0 : wide 0 = Even.spec.piece := by decide +kernel
    have w3 : wide (2 + 1) = Odd.P := by rw [Odd.same.1]; rfl
    rw [← w0]
    refine narrow (by omega) (by omega) (narrow (by omega) (by omega) (narrow (by omega) (by omega) ?_))
    rw [w3]
    exact Odd.reducible (by omega) (by unfold Piece.J; split_ifs <;> omega)

end Fan3

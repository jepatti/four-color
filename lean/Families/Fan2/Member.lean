import Fam.Round
import Fan2.Small

/-!
# The n−2 fan

A hub with `N` sides whose neighbors, going round, are two ring faces and `N − 2` pentagons.
-/
open Fam Fam.Piece FCT.Dred.Conf

namespace Fan2

/-- the n−2 fan with a hub of `N` sides -/
def member (N : ℕ) : FCT.Dred.Conf := Odd.spec.piece.conf (N - 4)

/-- **Which configuration this is**: `N + 1` ring faces, `N - 1` inner faces, and what lies round the hub (`0` stands for a ring face). -/
theorem shape {N : ℕ} (hN : 6 ≤ N) : (member N).k = N + 1 ∧ (member N).nF = (member N).k + (N - 1) ∧
    ∃ y, (member N).Around y ([0, 0] ++ List.replicate (N - 2) 5) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
  have e : Odd.spec.piece.l = 1 ∧ Odd.spec.piece.t = 0 := by decide +kernel
  simp only [member, Nat.add_sub_cancel]
  refine ⟨by rw [Piece.conf_k, Piece.k, e.1], by rw [Piece.conf_k, Piece.conf_nF, Piece.k, Piece.p0, e.1, e.2]; omega, ?_⟩
  have hn : 2 ≤ n := by omega
  have h := Piece.hub_of (P := Odd.spec.piece) (Piece.ok_of (by decide +kernel)) hn (w := [0, 0, 5]) (by decide +kernel)
  rw [show [0, 0, 5] ++ List.replicate (n + 1) 5 = [0, 0] ++ List.replicate (n + 4 - 2) 5 by
    rw [show n + 4 - 2 = n + 1 + 1 by omega, List.replicate_succ (n := n + 1)]; rfl] at h
  exact ⟨_, h⟩

end Fan2

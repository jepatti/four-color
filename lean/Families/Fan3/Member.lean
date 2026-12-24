import Fam.Round
import Fan3.Small

/-!
# The n−3 fan

A hub with `N` sides whose neighbors, going round, are three ring faces and `N − 3` pentagons.
-/
open Fam Fam.Piece FCT.Dred.Conf

namespace Fan3

/-- the n−3 fan with a hub of `N` sides -/
def member (N : ℕ) : FCT.Dred.Conf := Even.spec.piece.conf (N - 5)

/-- **Which configuration this is**: `N + 1` ring faces, `N - 2` inner faces, and what lies round the hub (`0` stands for a ring face). -/
theorem shape {N : ℕ} (hN : 6 ≤ N) : (member N).k = N + 1 ∧ (member N).nF = (member N).k + (N - 2) ∧
    ∃ y, (member N).Around y ([0, 0, 0] ++ List.replicate (N - 3) 5) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 5 := ⟨N - 5, by omega⟩
  have e : Even.spec.piece.l = 2 ∧ Even.spec.piece.t = 0 := by decide +kernel
  simp only [member, Nat.add_sub_cancel]
  refine ⟨by rw [Piece.conf_k, Piece.k, e.1], by rw [Piece.conf_k, Piece.conf_nF, Piece.k, Piece.p0, e.1, e.2]; omega, ?_⟩
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by omega
  · exact ⟨niS Even.spec.piece.a0, around_of (by decide +kernel)⟩
  have h := Piece.hub_of (P := Even.spec.piece) (Piece.ok_of (by decide +kernel)) hn (w := [0, 0, 0, 5]) (by decide +kernel)
  rw [show [0, 0, 0, 5] ++ List.replicate (n + 1) 5 = [0, 0, 0] ++ List.replicate (n + 5 - 3) 5 by
    rw [show n + 5 - 3 = n + 1 + 1 by omega, List.replicate_succ (n := n + 1)]; rfl] at h
  exact ⟨_, h⟩

end Fan3

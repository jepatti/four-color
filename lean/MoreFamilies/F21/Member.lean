import More.Shape
import F21.Small

/-!
# The family of the configurations 21/99/396

A hub with `N` sides whose neighbors, going round, are three ring faces, two hexagons and pentagons. Its members are the configurations 21/99/396 of Robertson, Sanders,
Seymour and Thomas and the larger ones that continue them.
-/
open Fam Fam.Piece FCT.Dred.Conf

namespace F21

/-- the member with a hub of `N` sides -/
def member (N : ℕ) : FCT.Dred.Conf := if N = 6 then six else if N = 7 then seven else Even.spec.piece.conf (N - 7)

/-- **Which configuration this is**: `N + 5` ring faces, `N + 1` inner faces, and what lies round the hub and round the others
(`FCT.Dred.Conf.Looks` says how to read it; `0` stands for a ring face). The smallest member has no run, so a ring face lies there. -/
theorem shape {N : ℕ} (hN : 6 ≤ N) : (member N).k = N + 5 ∧ (member N).nF = (member N).k + (N + 1) ∧
    (member N).Looks ([0, 0, 0, 6, 6] ++ List.replicate (N - 5) 5)
      [(0, 3, [N, 0, 0, 0, 6, 6]), (0, 4, [N, 6, 6, 6, 6, 5]), (0, 5, [N, 6, 6, 0, if N = 6 then 0 else 5]), (1, 4, [6, 0, 0, 0, 6, 6]), (2, 3, [6, 6, 0, 0, 0, 6]), (2, 4, [6, 6, 0, 0, 0, 5])] := by
  obtain rfl | rfl | h : N = 6 ∨ N = 7 ∨ 7 < N := by omega
  · exact ⟨by decide +kernel, by decide +kernel, looks_of 10 (by decide +kernel)⟩
  · exact ⟨by decide +kernel, by decide +kernel, looks_of 8 (by decide +kernel)⟩
  have em : member N = Even.spec.piece.conf (N - 7) := by unfold member; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [em]
  clear em hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 7 := ⟨N - 7, by omega⟩
  rw [Nat.add_sub_cancel]
  have e : Even.spec.piece.l = 8 ∧ Even.spec.piece.t = 5 := by decide +kernel
  refine ⟨by rw [Piece.conf_k, Piece.k, e.1], by rw [Piece.conf_k, Piece.conf_nF, Piece.k, Piece.p0, e.1, e.2]; omega, ?_⟩
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by omega
  · exact looks_of (niS Even.spec.piece.a0) (by decide +kernel)
  have h := Piece.looks_of (P := Even.spec.piece) (Piece.ok_of (by decide +kernel)) hn (h := [0, 0, 0, 6, 6, 5])
    (r := [(0, 3, [none, some 0, some 0, some 0, some 6, some 6]), (0, 4, [none, some 6, some 6, some 6, some 6, some 5]), (0, 5, [none, some 6, some 6, some 0, some 5]), (1, 4, [some 6, some 0, some 0, some 0, some 6, some 6]), (2, 3, [some 6, some 6, some 0, some 0, some 0, some 6]), (2, 4, [some 6, some 6, some 0, some 0, some 0, some 5])])
    (by decide +kernel) (by decide +kernel)
  rw [show ([0, 0, 0, 6, 6, 5] : List ℕ).length + (n + 1) = n + 7 by simp only [List.length_cons, List.length_nil]; omega] at h
  rw [ite_eq_right (show n + 7 ≠ 6 by omega), show n + 7 - 5 = 1 + (n + 1) by omega, List.replicate_add]
  exact h

end F21

import More.Shape
import F326.Small

/-!
# The family of the configurations 326/333/409

A hub with `N` sides whose neighbors, going round, are three ring faces, an octagon and pentagons. Its members are the configurations 326/333/409 of Robertson, Sanders,
Seymour and Thomas and the larger ones that continue them.
-/
open Fam Fam.Piece FCT.Dred.Conf

namespace F326

/-- the member with a hub of `N` sides -/
def member (N : ℕ) : FCT.Dred.Conf := if N = 5 then five else if N = 6 then six else Odd.spec.piece.conf (N - 6)

/-- **Which configuration this is**: `N + 5` ring faces, `N + 3` inner faces, and what lies round the hub and round the others
(`FCT.Dred.Conf.Looks` says how to read it; `0` stands for a ring face). The smallest member has no run, so a ring face lies there. -/
theorem shape {N : ℕ} (hN : 5 ≤ N) : (member N).k = N + 5 ∧ (member N).nF = (member N).k + (N + 3) ∧
    (member N).Looks ([0, 0, 0, 8] ++ List.replicate (N - 4) 5)
      [(0, 3, [N, 0, 5, 5, 0, 5, 5, 5]), (0, 4, [N, 8, 5, 0, if N = 5 then 0 else 5]), (1, 2, [8, 0, 0, 5, 5]), (1, 3, [8, 5, 5, 0, 0]), (1, 5, [8, 0, 0, 0, 5]), (1, 6, [8, 5, 0, 0, 5]), (3, 3, [5, 0, 0, 0, 5])] := by
  obtain rfl | rfl | h : N = 5 ∨ N = 6 ∨ 6 < N := by omega
  · exact ⟨by decide +kernel, by decide +kernel, looks_of 10 (by decide +kernel)⟩
  · exact ⟨by decide +kernel, by decide +kernel, looks_of 8 (by decide +kernel)⟩
  have em : member N = Odd.spec.piece.conf (N - 6) := by unfold member; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [em]
  clear em hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 6 := ⟨N - 6, by omega⟩
  rw [Nat.add_sub_cancel]
  have e : Odd.spec.piece.l = 7 ∧ Odd.spec.piece.t = 6 := by decide +kernel
  refine ⟨by rw [Piece.conf_k, Piece.k, e.1], by rw [Piece.conf_k, Piece.conf_nF, Piece.k, Piece.p0, e.1, e.2]; omega, ?_⟩
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by omega
  · exact looks_of (niS Odd.spec.piece.a0) (by decide +kernel)
  have h := Piece.looks_of (P := Odd.spec.piece) (Piece.ok_of (by decide +kernel)) hn (h := [0, 0, 0, 8, 5])
    (r := [(0, 3, [none, some 0, some 5, some 5, some 0, some 5, some 5, some 5]), (0, 4, [none, some 8, some 5, some 0, some 5]), (1, 2, [some 8, some 0, some 0, some 5, some 5]), (1, 3, [some 8, some 5, some 5, some 0, some 0]), (1, 5, [some 8, some 0, some 0, some 0, some 5]), (1, 6, [some 8, some 5, some 0, some 0, some 5]), (3, 3, [some 5, some 0, some 0, some 0, some 5])])
    (by decide +kernel) (by decide +kernel)
  rw [show ([0, 0, 0, 8, 5] : List ℕ).length + (n + 1) = n + 6 by simp only [List.length_cons, List.length_nil]; omega] at h
  rw [ite_eq_right (show n + 6 ≠ 5 by omega), show n + 6 - 4 = 1 + (n + 1) by omega, List.replicate_add]
  exact h

end F326

import Fam.Round
import HexTail.Small

/-!
# The hexagon tail

A hub with `N` sides whose neighbors, going round, are three ring faces, a hexagon and `N − 4` pentagons; behind the hexagon lie another hexagon and a pentagon.
-/
open Fam Fam.Piece FCT.Dred.Conf

namespace HexTail

/-- the hexagon tail with a hub of `N` sides -/
def member (N : ℕ) : FCT.Dred.Conf := if N = 6 then six else if N = 7 then seven else Even.spec.piece.conf (N - 7)

/-- **Which configuration this is**: `N + 2` ring faces, `N` inner faces, and what lies round the hub and behind it (`0` stands for a ring face). -/
theorem shape {N : ℕ} (hN : 6 ≤ N) : (member N).k = N + 2 ∧ (member N).nF = (member N).k + N ∧
    ∃ y, (member N).Around y ([0, 0, 0, 6] ++ List.replicate (N - 4) 5) ∧
      let z := (member N).across y 3
      (member N).Around z [N, 0, 0, 0, 6, 5] ∧
      let x := (member N).across z 4
      (member N).Around x [6, 0, 0, 0, 5, 5] := by
  obtain rfl | rfl | h : N = 6 ∨ N = 7 ∨ 7 < N := by omega
  · exact ⟨by decide +kernel, by decide +kernel, 10, around_of (by decide +kernel), around_of (by decide +kernel), around_of (by decide +kernel)⟩
  · exact ⟨by decide +kernel, by decide +kernel, 8, around_of (by decide +kernel), around_of (by decide +kernel), around_of (by decide +kernel)⟩
  have em : member N = Even.spec.piece.conf (N - 7) := by unfold member; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [em]
  clear em hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 7 := ⟨N - 7, by omega⟩
  rw [Nat.add_sub_cancel]
  have e : Even.spec.piece.l = 5 ∧ Even.spec.piece.t = 4 := by decide +kernel
  refine ⟨by rw [Piece.conf_k, Piece.k, e.1], by rw [Piece.conf_k, Piece.conf_nF, Piece.k, Piece.p0, e.1, e.2]; omega, ?_⟩
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by omega
  · exact ⟨niS Even.spec.piece.a0, around_of (by decide +kernel), around_of (by decide +kernel), around_of (by decide +kernel)⟩
  have ok : Even.spec.piece.Ok := Piece.ok_of (by decide +kernel)
  have hub : Even.spec.piece.hubOK [0, 0, 0, 6, 5, 5] = true := by decide +kernel
  have h := Piece.hub_of ok hn hub
  rw [show [0, 0, 0, 6, 5, 5] ++ List.replicate (n + 1) 5 = [0, 0, 0, 6] ++ List.replicate (n + 7 - 4) 5 by
    rw [show n + 7 - 4 = n + 1 + 2 by omega, List.replicate_succ (n := n + 2), List.replicate_succ (n := n + 1)]; rfl] at h
  refine ⟨_, h, ?_⟩
  have h1 := Piece.across_of (i := 3) (c := niS Even.spec.piece.a0) ok hn (by decide +kernel)
  have a1 := Piece.around_of (c := Even.spec.piece.e0 (Even.spec.piece.st^[3] (niS Even.spec.piece.a0))) (N := n + 7)
    (w := [none, some 0, some 0, some 0, some 6, some 5]) ok hn (by decide +kernel) fun i hi hi' => by
      obtain rfl : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp_all
      have := Piece.hub_size ok hn hub (j := 3) (by decide)
      rw [show Even.spec.piece.e0 (Even.spec.piece.st^[0] (Even.spec.piece.e0 (Even.spec.piece.st^[3] (niS Even.spec.piece.a0)))) =
        Even.spec.piece.st^[3] (niS Even.spec.piece.a0) by decide +kernel, this]
      simp only [List.length_cons, List.length_nil]; omega
  have h2 := Piece.across_of (i := 4) (c := Even.spec.piece.e0 (Even.spec.piece.st^[3] (niS Even.spec.piece.a0))) ok hn (by decide +kernel)
  have a2 := Piece.around_of (c := Even.spec.piece.e0 (Even.spec.piece.st^[4] (Even.spec.piece.e0 (Even.spec.piece.st^[3] (niS Even.spec.piece.a0)))))
    (N := 0) (w := [some 6, some 0, some 0, some 0, some 5, some 5]) ok hn (by decide +kernel) fun i hi hi' => by
      simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp at hi'
  simp only [h1, h2]
  exact ⟨a1, a2⟩

end HexTail

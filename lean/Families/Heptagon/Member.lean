import Fam.Round
import Heptagon.Small

/-!
# The heptagon

A hub with `N` sides whose neighbors, going round, are three ring faces, a heptagon and `N − 4` pentagons, and behind the heptagon two more pentagons.
-/
open Fam Fam.Piece FCT.Dred.Conf

namespace Heptagon

/-- the heptagon with a hub of `N` sides -/
def member (N : ℕ) : FCT.Dred.Conf := if N = 5 then five else if N = 6 then six else Odd.spec.piece.conf (N - 6)

/-- **Which configuration this is**: `N + 3` ring faces, `N` inner faces, and what lies round the hub and behind it (`0` stands for a ring face). -/
theorem shape {N : ℕ} (hN : 5 ≤ N) : (member N).k = N + 3 ∧ (member N).nF = (member N).k + N ∧
    ∃ y, (member N).Around y ([0, 0, 0, 7] ++ List.replicate (N - 4) 5) ∧
      let z := (member N).across y 3
      (member N).Around z [N, 0, 0, 0, 5, 5, 5] := by
  obtain rfl | rfl | h : N = 5 ∨ N = 6 ∨ 6 < N := by omega
  · exact ⟨by decide +kernel, by decide +kernel, 19, around_of (by decide +kernel), around_of (by decide +kernel)⟩
  · exact ⟨by decide +kernel, by decide +kernel, 19, around_of (by decide +kernel), around_of (by decide +kernel)⟩
  have em : member N = Odd.spec.piece.conf (N - 6) := by unfold member; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [em]
  clear em hN
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 6 := ⟨N - 6, by omega⟩
  rw [Nat.add_sub_cancel]
  have e : Odd.spec.piece.l = 5 ∧ Odd.spec.piece.t = 3 := by decide +kernel
  refine ⟨by rw [Piece.conf_k, Piece.k, e.1], by rw [Piece.conf_k, Piece.conf_nF, Piece.k, Piece.p0, e.1, e.2]; omega, ?_⟩
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := by omega
  · exact ⟨niS Odd.spec.piece.a0, around_of (by decide +kernel), around_of (by decide +kernel)⟩
  have ok : Odd.spec.piece.Ok := Piece.ok_of (by decide +kernel)
  have hub : Odd.spec.piece.hubOK [0, 0, 0, 7, 5] = true := by decide +kernel
  have h := Piece.hub_of ok hn hub
  rw [show [0, 0, 0, 7, 5] ++ List.replicate (n + 1) 5 = [0, 0, 0, 7] ++ List.replicate (n + 6 - 4) 5 by
    rw [show n + 6 - 4 = n + 1 + 1 by omega, List.replicate_succ (n := n + 1)]; rfl] at h
  refine ⟨_, h, ?_⟩
  have h1 := Piece.across_of (i := 3) (c := niS Odd.spec.piece.a0) ok hn (by decide +kernel)
  have a1 := Piece.around_of (c := Odd.spec.piece.e0 (Odd.spec.piece.st^[3] (niS Odd.spec.piece.a0))) (N := n + 6)
    (w := [none, some 0, some 0, some 0, some 5, some 5, some 5]) ok hn (by decide +kernel) fun i hi hi' => by
      obtain rfl : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; interval_cases i <;> simp_all
      have := Piece.hub_size ok hn hub (j := 3) (by decide)
      rw [show Odd.spec.piece.e0 (Odd.spec.piece.st^[0] (Odd.spec.piece.e0 (Odd.spec.piece.st^[3] (niS Odd.spec.piece.a0)))) =
        Odd.spec.piece.st^[3] (niS Odd.spec.piece.a0) by decide +kernel, this]
      simp only [List.length_cons, List.length_nil]; omega
  simp only [h1]
  exact a1

end Heptagon

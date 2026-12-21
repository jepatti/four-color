import FourColor.CfQuiz

/-!
# The fan construction program for every n

All fixed-n fan configurations (odd F7..F17, even G6..G14) are built by one program
pattern in the hub arity `n`.  Programs are read right to left (the last step is the
first construction step).
-/

namespace FourColor

/-- The construction program of the fan: a face of arity `n` with `n - 2` consecutive
pentagon neighbours.  Valid for `n ≥ 6`. -/
def fanProg (n : ℕ) : CProg :=
  [.H, .R 1, .H, .R 2, .H, .R n, .Y, .R (n - 2), .H, .R 1, .Y, .R (n - 2)] ++
  (List.replicate (n - 5) [CpStep.H, .R (n - 2)]).flatten ++
  [.Y, .R (n - 4)] ++ List.replicate (n - 4) CpStep.Y

theorem fanProg_isConfig (n : ℕ) (h : 6 ≤ n) : ConfigProg (fanProg n) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [fanProg, List.mem_append, List.mem_cons, List.mem_flatten, List.mem_replicate,
      List.not_mem_nil] at hs
    rcases hs with ((hs | ⟨l, ⟨-, rfl⟩, hs⟩) | hs) | ⟨-, rfl⟩
    · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hs <;>
        first | trivial | exact absurd hs (by simp)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> trivial
    · rcases hs with rfl | rfl | hs <;> first | trivial | exact absurd hs (by simp)
    · trivial
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    have e : fanProg (k + 5) = ([.H, .R 1, .H, .R 2, .H, .R (k + 5), .Y, .R (k + 3), .H, .R 1, .Y,
        .R (k + 3)] ++ (List.replicate k [CpStep.H, .R (k + 3)]).flatten ++ [.Y, .R (k + 1)] ++
        List.replicate k CpStep.Y) ++ [.Y] := by
      simp [fanProg, show k + 5 - 4 = k + 1 by omega, show k + 5 - 2 = k + 3 by omega,
        List.replicate_succ']
    rw [e, List.getLast?_concat]

end FourColor

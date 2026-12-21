import FourColor.Genred.Fan.FanEdges
import FourColor.Genred.Fan.FanAllN
import FourColor.Lean632.LiftCheckA

/-! # The adjacency rows of the fan, for every n -/

namespace FourColor

open _root_.List

theorem singleMask_eq : ∀ N i : ℕ, singleMask N i = (range N).map (fun p => p == i) := by
  intro N
  induction N with
  | zero => intro i; rfl
  | succ N ih =>
    intro i
    rw [range_succ_eq_map, map_cons, map_map]
    cases i with
    | zero =>
      simp only [singleMask, beq_self_eq_true, cons.injEq, true_and]
      apply (eq_replicate_iff.mpr ⟨by simp, by simp⟩).symm
    | succ i =>
      simp only [singleMask, ih, cons.injEq]
      refine ⟨by simp, ?_⟩
      apply map_congr_left; intro x _; simp

theorem RYH_fanProg (n : ℕ) : RYH (fanProg n) := by
  intro s hs
  simp only [fanProg, mem_append, mem_cons, mem_flatten, mem_replicate, not_mem_nil, or_false] at hs
  aesop

/-- **The adjacency rows of the fan**, in closed form from `fanE`. -/
theorem adjRow_fan (m i : ℕ) : adjRow (fanProg (m + 6)) i =
    (range (2 * m + 12)).map (nbr (fanE m) (fun p => p == i)) := by
  have hR : cprsize (fanProg (m + 6)) = m + 7 := cprsize_fan m
  have hK : cpksize (fanProg (m + 6)) = m + 5 := cpksize_fan m
  have hrange : range (2 * m + 12) = range (m + 7) ++ range' (m + 7) (m + 5) := by
    rw [show 2 * m + 12 = (m + 7) + (m + 5) by omega, range_add]
    simp [range'_eq_map_range, add_comm]
  have hmask : posMask (cprsize (fanProg (m + 6))) (cpksize (fanProg (m + 6))) i =
      ⟨(range (m + 7)).map (fun p => p == i), (range' (m + 7) (m + 5)).map (fun p => p == i)⟩ := by
    rw [posMask, hR, hK, singleMask_eq, show m + 7 + (m + 5) = 2 * m + 12 by omega, hrange, map_append]
    simp
  have hnd : (range (m + 7) ++ range' (m + 7) (m + 5)).Nodup := by
    rw [← hrange]; exact nodup_range
  rw [adjRow, hmask, cpadj_eq_nbr _ _ _ _ (RYH_fanProg _) hnd (by simp [hR]) (by simp [hK]),
    adjE_fan, hrange, map_append]

end FourColor

#print axioms FourColor.adjRow_fan

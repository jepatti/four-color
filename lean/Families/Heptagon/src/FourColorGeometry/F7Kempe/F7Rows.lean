import FourColorGeometry.F7Kempe.F7Edges
import FourColorGeometry.Fan.FanColor

/-! # The adjacency rows of F7, every hub degree `j + 8` -/

namespace FourColor

open _root_.List

theorem cprsize_f7BM (i : ℕ) : cprsize (f7B i) = i + 11 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [f7B]; simp only [cons_append, nil_append, cprsize, ih]

theorem cpksize_f7BM (i : ℕ) : cpksize (f7B i) = i + 5 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [f7B]; simp only [cons_append, nil_append, cpksize, ih]

theorem cprsize_f7M (j : ℕ) : cprsize (f7Prog j) = j + 11 := by
  rw [f7Prog]; simp only [cons_append, nil_append, cprsize, cprsize_f7BM]

theorem cpksize_f7M (j : ℕ) : cpksize (f7Prog j) = j + 8 := by
  rw [f7Prog]; simp only [cons_append, nil_append, cpksize, cpksize_f7BM]

theorem RYH_f7BM (i : ℕ) : RYH (f7B i) := by
  induction i with
  | zero =>
    intro s hs; simp only [f7B, f7Tail, mem_cons, not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | succ i ih =>
    intro s hs
    simp only [f7B, cons_append, nil_append, mem_cons] at hs
    rcases hs with rfl | rfl | rfl | rfl | hs
    · simp
    · simp
    · simp
    · simp
    · exact ih s hs

theorem RYH_f7 (j : ℕ) : RYH (f7Prog j) := by
  intro s hs
  simp only [f7Prog, cons_append, nil_append, mem_cons] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | hs
  all_goals first | simp | exact RYH_f7BM j s hs

/-- **The adjacency rows of F7**, in closed form from `f7EM`. -/
theorem adjRow_f7M (j i : ℕ) : adjRow (f7Prog j) i =
    (range (2 * j + 19)).map (nbr (f7EM j) (fun p => p == i)) := by
  have hR := cprsize_f7M j
  have hK := cpksize_f7M j
  have hrange : range (2 * j + 19) = range (j + 11) ++ range' (j + 11) (j + 8) := by
    rw [show 2 * j + 19 = (j + 11) + (j + 8) by omega, range_add]
    simp [range'_eq_map_range, add_comm]
  have hmask : posMask (cprsize (f7Prog j)) (cpksize (f7Prog j)) i =
      ⟨(range (j + 11)).map (fun p => p == i), (range' (j + 11) (j + 8)).map (fun p => p == i)⟩ := by
    rw [posMask, hR, hK, singleMask_eq, show j + 11 + (j + 8) = 2 * j + 19 by omega, hrange, map_append]
    simp
  have hnd : (range (j + 11) ++ range' (j + 11) (j + 8)).Nodup := by
    rw [← hrange]; exact nodup_range
  rw [adjRow, hmask, cpadj_eq_nbr _ _ _ _ (RYH_f7 _) hnd (by simp [hR]) (by simp [hK]),
    adjE_f7M, hrange, map_append]

/-- A row bit of `f7Prog j` is an edge of `f7EM j`. -/
theorem f7_rowbit {j k p : ℕ} (hp : p < 2 * j + 19)
    (h : (adjRow (f7Prog j) k).getD p false = true) :
    ∃ e ∈ f7EM j, (e.1 = p ∧ e.2 = k) ∨ (e.2 = p ∧ e.1 = k) := by
  rw [adjRow_f7M, getD_map_range, if_pos hp] at h
  simpa [nbr, any_eq_true] using h

end FourColor


import FourColorGeometry.F7.F7Adj
import FourColorGeometry.Fan.FanRows
import FourColorGeometry.Fan.FanNoLift

/-! # The adjacency rows of F7(n), for every n -/

namespace FourColor

open _root_.List

theorem RYH_f7B (j : ℕ) : RYH (f7B j) := by
  induction j with
  | zero => intro s hs; simp only [f7B, f7Tail, mem_cons, not_mem_nil, or_false] at hs; aesop
  | succ j ih =>
    intro s hs
    rw [f7B] at hs
    simp only [cons_append, nil_append, mem_cons] at hs
    rcases hs with rfl | rfl | rfl | rfl | hs
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨_, rfl⟩
    · exact ih s hs

theorem RYH_f7Prog (j : ℕ) : RYH (f7Prog j) := by
  intro s hs
  rw [f7Prog] at hs
  simp only [cons_append, nil_append, mem_cons] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | hs
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl ⟨_, rfl⟩
  · exact RYH_f7B j s hs

theorem f7_range (j : ℕ) : range (2 * j + 19) = range (j + 11) ++ range' (j + 11) (j + 8) := by
  rw [show 2 * j + 19 = (j + 11) + (j + 8) by omega, range_add]
  simp [range'_eq_map_range, add_comm]

/-- **The adjacency rows of F7**, in closed form from `f7E`. -/
theorem adjRow_f7 (j i : ℕ) : adjRow (f7Prog j) i =
    (range (2 * j + 19)).map (nbr (f7E j) (fun p => p == i)) := by
  have hR := cprsize_f7 j
  have hK := cpksize_f7 j
  have hmask : posMask (cprsize (f7Prog j)) (cpksize (f7Prog j)) i =
      ⟨(range (j + 11)).map (fun p => p == i), (range' (j + 11) (j + 8)).map (fun p => p == i)⟩ := by
    rw [posMask, hR, hK, singleMask_eq, show j + 11 + (j + 8) = 2 * j + 19 by omega, f7_range,
      map_append]
    simp
  have hnd : (range (j + 11) ++ range' (j + 11) (j + 8)).Nodup := by
    rw [← f7_range]; exact nodup_range
  rw [adjRow, hmask, cpadj_eq_nbr _ _ _ _ (RYH_f7Prog _) hnd (by simp [hR]) (by simp [hK]),
    adjE_f7, f7_range, map_append]

theorem rows_adj7 {j k p : ℕ}
    (h : ((adjRows (f7Prog j)).getD k []).getD p false = true) : Adj7 j p k := by
  unfold adjRows at h
  rw [getD_map_range] at h
  split_ifs at h with hk
  · rw [adjRow_f7, getD_map_range] at h
    split_ifs at h with hp
    · simpa [Adj7] using h
  · simp at h

theorem adj7_rows {j k p : ℕ} (hk : k < 2 * j + 19) (hp : p < 2 * j + 19) (h : Adj7 j p k) :
    ((adjRows (f7Prog j)).getD k []).getD p false = true := by
  unfold adjRows
  have hN : cprsize (f7Prog j) + cpksize (f7Prog j) = 2 * j + 19 := by
    rw [cprsize_f7, cpksize_f7]; omega
  rw [hN, getD_map_range, if_pos hk, adjRow_f7, getD_map_range, if_pos hp]
  simpa [Adj7] using h

end FourColor

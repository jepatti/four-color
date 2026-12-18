import FourColorGeometry.Fan3N.F3Adj
import FourColorGeometry.Fan.FanNoLift

/-! # Adjacency rows of the n − 3 fan, every `n = m + 6` -/

namespace FourColor

open _root_.List

theorem RYH_fan3 (n : ℕ) : RYH (fan3N n) := fun s hs =>
  RYH_fanProg n s (by rw [fanProg_split]; exact mem_cons_of_mem _ (mem_cons_of_mem _ hs))

theorem fan3_range (m : ℕ) : range (2 * m + 11) = range (m + 7) ++ range' (m + 7) (m + 4) := by
  rw [show 2 * m + 11 = (m + 7) + (m + 4) by omega, range_add]
  simp [range'_eq_map_range, add_comm]

theorem adjRow_fan3 (m i : ℕ) : adjRow (fan3N (m + 6)) i =
    (range (2 * m + 11)).map (nbr (fan3E m) (fun p => p == i)) := by
  have hR := cprsize_fan3 m
  have hK := cpksize_fan3 m
  have hmask : posMask (cprsize (fan3N (m + 6))) (cpksize (fan3N (m + 6))) i =
      ⟨(range (m + 7)).map (fun p => p == i), (range' (m + 7) (m + 4)).map (fun p => p == i)⟩ := by
    rw [posMask, hR, hK, singleMask_eq, show m + 7 + (m + 4) = 2 * m + 11 by omega, fan3_range,
      map_append]
    simp
  have hnd : (range (m + 7) ++ range' (m + 7) (m + 4)).Nodup := by
    rw [← fan3_range]; exact nodup_range
  rw [adjRow, hmask, cpadj_eq_nbr _ _ _ _ (RYH_fan3 _) hnd (by simp [hR]) (by simp [hK]),
    adjE_fan3, fan3_range, map_append]

theorem rows_adj3 {m k p : ℕ}
    (h : ((adjRows (fan3N (m + 6))).getD k []).getD p false = true) : Adj3 m p k := by
  unfold adjRows at h
  rw [getD_map_range] at h
  split_ifs at h with hk
  · rw [adjRow_fan3, getD_map_range] at h
    split_ifs at h with hp
    · simpa [Adj3] using h
  · simp at h

theorem adj3_rows {m k p : ℕ} (hk : k < 2 * m + 11) (hp : p < 2 * m + 11) (h : Adj3 m p k) :
    ((adjRows (fan3N (m + 6))).getD k []).getD p false = true := by
  unfold adjRows
  have hN : cprsize (fan3N (m + 6)) + cpksize (fan3N (m + 6)) = 2 * m + 11 := by
    rw [cprsize_fan3, cpksize_fan3]; omega
  rw [hN, getD_map_range, if_pos hk, adjRow_fan3, getD_map_range, if_pos hp]
  simpa [Adj3] using h

end FourColor

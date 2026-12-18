import FourColorGeometry.H6.H6Adj
import FourColorGeometry.Fan.FanRows
import FourColorGeometry.Fan.FanNoLift

/-! # The adjacency rows of H6(n), for every n ≥ 9 -/

namespace FourColor

open _root_.List

theorem RYH_h6Y (j : ℕ) : RYH (h6Y j) := by
  intro s hs
  simp only [h6Y, h6Tail, mem_append, mem_replicate, mem_cons, not_mem_nil, or_false] at hs
  rcases hs with ⟨-, rfl⟩ | hs
  · exact Or.inr (Or.inl rfl)
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;>
      first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)

theorem RYH_h6P (j : ℕ) : ∀ i, RYH (h6P i j) := by
  intro i
  induction i with
  | zero =>
    intro s hs
    simp only [h6P, h6Mid, mem_append, mem_cons, not_mem_nil, or_false] at hs
    rcases hs with (rfl | rfl | rfl | rfl | rfl | rfl) | hs
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨_, rfl⟩
    · exact RYH_h6Y j s hs
  | succ i ih =>
    intro s hs
    simp only [h6P, mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl ⟨_, rfl⟩
    · exact ih s hs

theorem RYH_h6Prog (j : ℕ) : RYH (h6Prog j) := RYH_h6P j j

theorem h6_range (j : ℕ) : range (2 * j + 20) = range (j + 11) ++ range' (j + 11) (j + 9) := by
  rw [show 2 * j + 20 = (j + 11) + (j + 9) by omega, range_add]
  simp [range'_eq_map_range, add_comm]

/-- **The adjacency rows of H6**, in closed form from `h6E`. -/
theorem adjRow_h6 (j i : ℕ) : adjRow (h6Prog (j + 2)) i =
    (range (2 * j + 20)).map (nbr (h6E j) (fun p => p == i)) := by
  have hR : cprsize (h6Prog (j + 2)) = j + 11 := cprsize_h6 (j + 2)
  have hK : cpksize (h6Prog (j + 2)) = j + 9 := cpksize_h6 (j + 2)
  have hmask : posMask (cprsize (h6Prog (j + 2))) (cpksize (h6Prog (j + 2))) i =
      ⟨(range (j + 11)).map (fun p => p == i), (range' (j + 11) (j + 9)).map (fun p => p == i)⟩ := by
    rw [posMask, hR, hK, singleMask_eq, show j + 11 + (j + 9) = 2 * j + 20 by omega, h6_range,
      map_append]
    simp
  have hnd : (range (j + 11) ++ range' (j + 11) (j + 9)).Nodup := by
    rw [← h6_range]; exact nodup_range
  rw [adjRow, hmask, cpadj_eq_nbr _ _ _ _ (RYH_h6Prog _) hnd (by simp [hR]) (by simp [hK]),
    adjE_h6, h6_range, map_append]

theorem rows_adj6 {j k p : ℕ}
    (h : ((adjRows (h6Prog (j + 2))).getD k []).getD p false = true) : Adj6 j p k := by
  unfold adjRows at h
  rw [getD_map_range] at h
  split_ifs at h with hk
  · rw [adjRow_h6, getD_map_range] at h
    split_ifs at h with hp
    · simpa [Adj6] using h
  · simp at h

theorem adj6_rows {j k p : ℕ} (hk : k < 2 * j + 20) (hp : p < 2 * j + 20) (h : Adj6 j p k) :
    ((adjRows (h6Prog (j + 2))).getD k []).getD p false = true := by
  unfold adjRows
  have hN : cprsize (h6Prog (j + 2)) + cpksize (h6Prog (j + 2)) = 2 * j + 20 := by
    rw [cprsize_h6, cpksize_h6]; omega
  rw [hN, getD_map_range, if_pos hk, adjRow_h6, getD_map_range, if_pos hp]
  simpa [Adj6] using h

end FourColor

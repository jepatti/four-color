import FourColorGeometry.Fan3N.F3Legal
import FourColorGeometry.Fan.FaceColor

/-! # Bands of the n − 3 fan contract, every hub degree `m + 6`

`bandL_fan3`: the band of contract edge `i` is the face pair `(ctr3E m).getD i`.
`mask_fan3`: the contract mask of `cfFan3N m` selects exactly `fan3CC m`.
`sp3_idx`: every contract pair `Sp3 m x y` is the face pair of a selected contract edge. -/

namespace FourColor

open _root_.List

theorem bandL_fan3 (m : ℕ) {i p : ℕ} (hi : i < 4 * m + 16) (hp : p < 2 * m + 11) :
    (bandL (fan3N (m + 6)) i).getD p false = true ↔
      p = ((ctr3E m).getD i (0, 0)).1 ∨ p = ((ctr3E m).getD i (0, 0)).2 := by
  have hL : ctrmsize (fan3N (m + 6)) = (ctr3E m).length := by rw [length_ctr3E, ctrmsize_fan3]
  have hb := ctrband_eq_band (fan3N (m + 6)) (range (m + 7)) (range' (m + 7) (m + 4))
    (singleMask (ctrmsize (fan3N (m + 6))) i) (RYH_fan3 _) (fan3N_isConfig (m + 6) (by omega)).2
    (by rw [range_append_range']; exact nodup_range) (by simp [cprsize_fan3])
    (by simp [cpksize_fan3]) (by rw [length_singleMask])
  rw [ctrE_fan3, hL] at hb
  rw [bandL, hL, hb]
  simp only [← map_append, range_append_range']
  rw [show m + 7 + (m + 4) = 2 * m + 11 by omega]
  rw [getD_map_range, if_pos hp, band_single _ _ _ (by rw [length_ctr3E]; omega)]
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h.symm

theorem mask_fan3 (m i : ℕ) : (cfcontractMask (cfFan3N m)).getD i false = true ↔ i ∈ fan3CC m := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [cfFan3N_prog, ctrmsize_fan3]; rw [mem_fan3CC] at h; unfold CC3 at h; omega

theorem fan3CC_lt {m i : ℕ} (h : i ∈ fan3CC m) : i < 4 * m + 16 := by
  rw [mem_fan3CC] at h; unfold CC3 at h; omega

/-- **Every contract pair is the face pair of a selected contract edge.** -/
theorem sp3_idx (m : ℕ) {x y : ℕ} (h : Sp3 m x y) :
    ∃ i ∈ fan3CC m, (ctr3E m).getD i (0, 0) = (x, y) := by
  have hA : (cheadE m).length = 14 := rfl
  have hB : (cblocksE m 0 (m + 1)).length = 3 * (m + 1) := length_cblocksE _ _ _
  have head : ∀ j, j < 14 → (ctrFanE m).getD j (0, 0) = (cheadE m).getD j (0, 0) := by
    intro j hj
    rw [ctrFanE, append_assoc, gD_app_left _ _ _ _ (by rw [hA]; exact hj)]
  have blk : ∀ t, t ≤ m → (ctrFanE m).getD (14 + (3 * t + 2)) (0, 0) = (4 + t, kf m (4 + t)) := by
    intro t ht
    rw [ctrFanE, append_assoc, gD_app_right _ _ _ _ (by rw [hA]; omega), hA,
      show 14 + (3 * t + 2) - 14 = 3 * t + 2 by omega,
      gD_app_left _ _ _ _ (by rw [hB]; omega), getD_cblocksE m (m + 1) 0 t (by omega)]
  have tl : ∀ t, t ≤ m → (ctrFanE m).getD (14 + 3 * (m + 1) + (t + 1)) (0, 0) =
      (kf m 1, kf m (4 + t)) := by
    intro t ht
    rw [ctrFanE, gD_app_right _ _ _ _ (by simp [hA, hB]),
      show (cheadE m ++ cblocksE m 0 (m + 1)).length = 14 + 3 * (m + 1) by simp [hA, hB],
      show 14 + 3 * (m + 1) + (t + 1) - (14 + 3 * (m + 1)) = t + 1 by omega, getD_ctailE _ _ ht]
  have hd : ∀ i, CC3 m i → i + 3 < 4 * m + 19 → ∀ a b, (ctrFanE m).getD (i + 3) (0, 0) = (a, b) →
      pi3 m a = x → pi3 m b = y → ∃ i ∈ fan3CC m, (ctr3E m).getD i (0, 0) = (x, y) := by
    intro i hc hi a b h ha hb
    refine ⟨i, mem_fan3CC.mpr hc, ?_⟩
    rw [getD_ctr3E m i hi, h]; simp [ha, hb]
  unfold Sp3 at h
  rcases h with ⟨hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hm, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨rfl, h1, h2, h3⟩
  · refine hd 3 (by unfold CC3; omega) (by omega) _ _ (head 6 (by omega)) ?_ ?_ <;>
      (try simp only [cheadE, kf, getD_cons_succ, getD_cons_zero])
    · rw [pi3_mid (by omega) le_rfl]
    · rw [pi3_hi (by omega)]; omega
  · refine hd 6 (by unfold CC3; omega) (by omega) _ _ (head 9 (by omega)) ?_ ?_ <;>
      (try simp only [cheadE, kf, getD_cons_succ, getD_cons_zero])
    · rw [pi3_hi (by omega)]; omega
    · rw [pi3_hi (by omega)]; omega
  · refine hd 4 (by unfold CC3; omega) (by omega) _ _ (head 7 (by omega)) ?_ ?_ <;>
      (try simp only [cheadE, kf, getD_cons_succ, getD_cons_zero])
    · rw [pi3_mid (by omega) (by omega)]
    · rw [pi3_hi (by omega)]; omega
  · refine hd 5 (by unfold CC3; omega) (by omega) _ _ (head 8 (by omega)) ?_ ?_ <;>
      (try simp only [cheadE, kf, getD_cons_succ, getD_cons_zero])
    · rw [pi3_m6]
    · rw [pi3_hi (by omega)]; omega
  · refine hd 7 (by unfold CC3; omega) (by omega) _ _ (head 10 (by omega)) ?_ ?_ <;>
      (try simp only [cheadE, kf, getD_cons_succ, getD_cons_zero])
    · rw [pi3_mid (by omega) (by omega)]
    · rw [pi3_hi (by omega)]; omega
  · refine hd 10 (by unfold CC3; omega) (by omega) _ _ (head 13 (by omega)) ?_ ?_ <;>
      (try simp only [cheadE, kf, getD_cons_succ, getD_cons_zero])
    · rw [pi3_hi (by omega)]; omega
    · rw [pi3_hi (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, x = t + 5 := ⟨x - 5, by omega⟩
    refine hd (3 * t + 13) (by unfold CC3; omega) (by omega) _ _
      (by rw [show 3 * t + 13 + 3 = 14 + (3 * t + 2) by omega, blk t (by omega)]) ?_ ?_ <;>
      (try simp only [kf])
    · rw [pi3_mid (by omega) (by omega)]; omega
    · rw [pi3_hi (by omega)]; omega
  · obtain ⟨t, rfl⟩ : ∃ t, y = m + 10 + t := ⟨y - (m + 10), by omega⟩
    refine hd (3 * m + 15 + t) (by unfold CC3; omega) (by omega) _ _ (by
      rw [show 3 * m + 15 + t + 3 = 14 + 3 * (m + 1) + (t + 1) by omega, tl t (by omega)]) ?_ ?_ <;>
      (try simp only [kf])
    · rw [pi3_hi (by omega)]; omega
    · rw [pi3_hi (by omega)]; omega

end FourColor


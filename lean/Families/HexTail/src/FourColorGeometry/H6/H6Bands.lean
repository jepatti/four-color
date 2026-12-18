import FourColorGeometry.H6.H6Legal
import FourColorGeometry.Fan.FaceColor

/-! # Bands of the H6 contract, every hub degree `j + 9`

`bandL_h6`: the band of contract edge `i` is the face pair `(h6C j).getD i`.
`mask_h6CC`: the contract mask of `cfH6 j` selects exactly `h6CC j`.
`h6_sp_idx`: every contract pair `Sp6 j x y` is the face pair of a selected contract edge. -/

namespace FourColor

open _root_.List

theorem bandL_h6 (j : ℕ) {i p : ℕ} (hi : i < 4 * j + 35) (hp : p < 2 * j + 20) :
    (bandL (h6Prog (j + 2)) i).getD p false = true ↔
      p = ((h6C j).getD i (0, 0)).1 ∨ p = ((h6C j).getD i (0, 0)).2 := by
  have hL : ctrmsize (h6Prog (j + 2)) = (h6C j).length := by rw [length_h6C, ctrmsize_h6]
  have hb := ctrband_eq_band (h6Prog (j + 2)) (range (j + 11)) (range' (j + 11) (j + 9))
    (singleMask (ctrmsize (h6Prog (j + 2))) i) (RYH_h6Prog _) (h6Prog_isConfig (j + 2)).2
    (by rw [range_append_range']; exact nodup_range) (by simp [cprsize_h6])
    (by simp [cpksize_h6]) (by rw [length_singleMask])
  rw [ctrE_h6, hL] at hb
  rw [bandL, hL, hb]
  simp only [← map_append, range_append_range']
  rw [show j + 11 + (j + 9) = 2 * j + 20 by omega]
  rw [getD_map_range, if_pos hp, band_single _ _ _ (by rw [length_h6C]; omega)]
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h.symm

theorem mask_h6CC (j i : ℕ) : (cfcontractMask (cfH6 j)).getD i false = true ↔ i ∈ h6CC j := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [cfH6_prog, ctrmsize_h6]; rw [mem_h6CC] at h; omega

theorem h6CC_lt {j i : ℕ} (h : i ∈ h6CC j) : i < 4 * j + 35 := by
  rw [mem_h6CC] at h; omega

section Idx
variable (j : ℕ)

theorem h6C_blk (n : ℕ) (hn : n < 3 * j + 6) : (h6C j).getD n (0, 0) =
    (blkC (j + 2) 0 1 [] 2 7 (j + 11)).getD n (0, 0) := by
  rw [h6C, getD_eq_getElem?_getD, getElem?_append_left (by rw [length_blkC]; omega),
    ← getD_eq_getElem?_getD]

theorem h6C_mid (r : ℕ) : (h6C j).getD (3 * j + 6 + r) (0, 0) =
    (h6MidC j ++ (yC (2 * j + 14) (j + 3) (h6L j) ++ h6TailC (2 * j + 14) 4 5 6 7 8 9 (2 * j + 15)
      (2 * j + 16) (2 * j + 17) (2 * j + 18) (2 * j + 19))).getD r (0, 0) := by
  rw [h6C, gD_app_right _ _ _ _ (by rw [length_blkC]; omega), length_blkC,
    show 3 * j + 6 + r - 3 * (j + 2) = r by omega]

theorem h6C_y (r : ℕ) (hr : r < j) : (h6C j).getD (3 * j + 15 + r) (0, 0) = (2 * j + 14, 2 * j + 10 - r) := by
  have hyl := length_yC (2 * j + 14) (j + 3) (h6L j) (by rw [length_h6L]; omega)
  rw [show 3 * j + 15 + r = 3 * j + 6 + (9 + r) by omega, h6C_mid,
    gD_app_right _ _ _ _ (by simp [h6MidC]), show 9 + r - (h6MidC j).length = r by simp [h6MidC],
    getD_eq_getElem?_getD, getElem?_append_left (by rw [hyl]; omega), ← getD_eq_getElem?_getD,
    getD_yC _ _ _ _ (by rw [length_h6L]; omega) r (by omega), getD_h6L j r hr]

theorem h6C_tail (r : ℕ) : (h6C j).getD (4 * j + 18 + r) (0, 0) =
    (h6TailC (2 * j + 14) 4 5 6 7 8 9 (2 * j + 15) (2 * j + 16) (2 * j + 17) (2 * j + 18)
      (2 * j + 19)).getD r (0, 0) := by
  have hyl := length_yC (2 * j + 14) (j + 3) (h6L j) (by rw [length_h6L]; omega)
  rw [show 4 * j + 18 + r = 3 * j + 6 + (9 + ((j + 3) + r)) by omega, h6C_mid,
    gD_app_right _ _ _ _ (by simp [h6MidC]),
    show 9 + ((j + 3) + r) - (h6MidC j).length = (j + 3) + r by simp [h6MidC],
    gD_app_right _ _ _ _ (by rw [hyl]; omega), hyl, show j + 3 + r - (j + 3) = r by omega]

end Idx

/-- **Every contract pair is the face pair of a selected contract edge**, up to orientation. -/
theorem h6_sp_idx (j : ℕ) {x y : ℕ} (h : Sp6 j x y) :
    ∃ i ∈ h6CC j, (h6C j).getD i (0, 0) = (x, y) ∨ (h6C j).getD i (0, 0) = (y, x) := by
  have mm : ∀ i, i ∈ h6CC j ↔ _ := fun i => mem_h6CC j i
  have mid : ∀ r, (h6C j).getD (3 * j + 6 + r) (0, 0) = _ := h6C_mid j
  have tl : ∀ r, (h6C j).getD (4 * j + 18 + r) (0, 0) = _ := h6C_tail j
  unfold Sp6 at h
  rcases h with ⟨rfl, rfl⟩ | ⟨h1, h2, h3, h4⟩ | ⟨rfl, h1, h2, h3⟩ |
    ⟨hj, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
    ⟨hj, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
  · refine ⟨0, (mm 0).mpr (Or.inl ⟨0, ⟨by omega, rfl⟩, rfl⟩), Or.inl ?_⟩
    rw [h6C_blk j 0 (by omega), show (0 : ℕ) = 3 * 0 from rfl,
      getD_blkC (0, 0) 2 7 (j + 2) 0 1 [] (j + 11) 0 (by omega)]
    simp
  · refine ⟨3 * (j + 12 - x), (mm _).mpr (Or.inl ⟨j + 12 - x, ⟨by omega, by omega⟩, rfl⟩), Or.inl ?_⟩
    rw [h6C_blk j _ (by omega), getD_blkC (0, 0) 2 7 (j + 2) 0 1 [] (j + 11) _ (by omega),
      if_neg (by omega), if_neg (by omega)]
    simp only [Prod.mk.injEq]; omega
  · rcases (by omega : y ≤ 2 * j + 10 ∨ y = 2 * j + 11 ∨ y = 2 * j + 12) with hy | rfl | rfl
    · refine ⟨3 * j + 15 + (2 * j + 10 - y), (mm _).mpr ?_, Or.inl ?_⟩
      · rcases Nat.mod_two_eq_zero_or_one j with hj | hj
        · exact Or.inr (Or.inl ⟨hj, Or.inr (Or.inl ⟨2 * j + 10 - y, ⟨by omega, by omega⟩, rfl⟩)⟩)
        · exact Or.inr (Or.inr ⟨hj, Or.inr (Or.inl ⟨2 * j + 10 - y, ⟨by omega, by omega⟩, rfl⟩)⟩)
      · rw [h6C_y j (2 * j + 10 - y) (by omega)]; simp only [Prod.mk.injEq, true_and]; omega
    · refine ⟨3 * j + 11, (mm _).mpr (Or.inr (Or.inl ⟨by omega, Or.inl (Or.inr (Or.inr rfl))⟩)), ?_⟩
      rw [show 3 * j + 11 = 3 * j + 6 + (0 + 1 + 1 + 1 + 1 + 1) by omega, mid]
      simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ] <;> simp
    · refine ⟨3 * j + 9, (mm _).mpr (Or.inr (Or.inr ⟨by omega, Or.inl (Or.inl rfl)⟩)), ?_⟩
      rw [show 3 * j + 9 = 3 * j + 6 + (0 + 1 + 1 + 1) by omega, mid]
      simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨3 * j + 10, (mm _).mpr (Or.inr (Or.inl ⟨hj, Or.inl (Or.inr (Or.inl rfl))⟩)), ?_⟩
    rw [show 3 * j + 10 = 3 * j + 6 + (0 + 1 + 1 + 1 + 1) by omega, mid]
    simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨3 * j + 6, (mm _).mpr (Or.inr (Or.inl ⟨hj, Or.inl (Or.inl rfl)⟩)), ?_⟩
    rw [show 3 * j + 6 = 3 * j + 6 + 0 by omega, mid]
    simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨4 * j + 18, (mm _).mpr (Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inl rfl))⟩)), ?_⟩
    rw [show 4 * j + 18 = 4 * j + 18 + 0 by omega, tl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨4 * j + 23, (mm _).mpr (Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)), ?_⟩
    rw [show 4 * j + 23 = 4 * j + 18 + (0 + 1 + 1 + 1 + 1 + 1) by omega, tl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨4 * j + 26, (mm _).mpr (Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩)), ?_⟩
    rw [show 4 * j + 26 = 4 * j + 18 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, tl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨4 * j + 30, (mm _).mpr (Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))⟩)), ?_⟩
    rw [show 4 * j + 30 = 4 * j + 18 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, tl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨4 * j + 34, (mm _).mpr (Or.inr (Or.inl ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))⟩)), ?_⟩
    rw [show 4 * j + 34 = 4 * j + 18 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, tl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨3 * j + 14, (mm _).mpr (Or.inr (Or.inr ⟨hj, Or.inl (Or.inr (Or.inr rfl))⟩)), ?_⟩
    rw [show 3 * j + 14 = 3 * j + 6 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, mid]
    simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨3 * j + 13, (mm _).mpr (Or.inr (Or.inr ⟨hj, Or.inl (Or.inr (Or.inl rfl))⟩)), ?_⟩
    rw [show 3 * j + 13 = 3 * j + 6 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, mid]
    simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨4 * j + 19, (mm _).mpr (Or.inr (Or.inr ⟨hj, Or.inr (Or.inr (Or.inl rfl))⟩)), ?_⟩
    rw [show 4 * j + 19 = 4 * j + 18 + (0 + 1) by omega, tl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨4 * j + 20, (mm _).mpr (Or.inr (Or.inr ⟨hj, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)), ?_⟩
    rw [show 4 * j + 20 = 4 * j + 18 + (0 + 1 + 1) by omega, tl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ] <;> simp
  · refine ⟨4 * j + 32, (mm _).mpr (Or.inr (Or.inr ⟨hj, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)), ?_⟩
    rw [show 4 * j + 32 = 4 * j + 18 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, tl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ] <;> simp

end FourColor


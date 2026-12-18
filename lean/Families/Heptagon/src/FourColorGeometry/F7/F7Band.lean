import FourColorGeometry.F7.F7Darts
import FourColorGeometry.Fan.FaceColor

/-! # The band of every kernel edge of F7(n): its two faces, every n -/

namespace FourColor

open _root_.List

/-- **The band of kernel edge `i` of `f7Prog j` is the pair of faces `(f7C j)[i]`.** -/
theorem bandL_f7 (j : ℕ) {i p : ℕ} (hi : i < 4 * j + 32) (hp : p < 2 * j + 19) :
    (bandL (f7Prog j) i).getD p false = true ↔
      p = ((f7C j).getD i (0, 0)).1 ∨ p = ((f7C j).getD i (0, 0)).2 := by
  have hL : ctrmsize (f7Prog j) = (f7C j).length := by rw [length_f7C, ctrmsize_f7]
  have hb := ctrband_eq_band (f7Prog j) (range (j + 11)) (range' (j + 11) (j + 8))
    (singleMask (ctrmsize (f7Prog j)) i) (RYH_f7Prog _) (f7Prog_isConfig j).2
    (by rw [range_append_range']; exact nodup_range) (by simp [cprsize_f7])
    (by simp [cpksize_f7]) (by rw [length_singleMask])
  rw [ctrE_f7, hL] at hb
  rw [bandL, hL, hb]
  simp only [← map_append, range_append_range']
  rw [getD_map_range, if_pos (by omega), band_single _ _ _ (by rw [length_f7C]; omega)]
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h.symm

/-- The band of a contract edge of `cfF7 U`, as a contract-forest edge. -/
theorem bandL_f7CC (U : ℕ) {i : ℕ} (hi : i ∈ f7CC U) :
    ∃ x y, Sp7 (2 * U + 1) x y ∧ ∀ p, p < 2 * (2 * U + 1) + 19 →
      ((bandL (f7Prog (2 * U + 1)) i).getD p false = true ↔ p = x ∨ p = y) := by
  have hlt : i < 4 * (2 * U + 1) + 32 := by rw [mem_f7CC] at hi; omega
  exact ⟨_, _, sp_of_f7CC hi, fun p hp => bandL_f7 _ hlt hp⟩

theorem mask_f7CC (U i : ℕ) : (cfcontractMask (cfF7 U)).getD i false = true ↔ i ∈ f7CC U := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [cfF7_prog, ctrmsize_f7]; rw [mem_f7CC] at h; omega

end FourColor


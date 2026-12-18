import FourColorGeometry.MW.MWSpider
import FourColorGeometry.MW.MWArity

/-! # Mixed wheels: contract mask, bands and lifted darts, every word -/

namespace FourColor
namespace MW

open _root_.List

variable {mid : List Bool} {last : Bool}

theorem ctrmsize_blkMid (b : Bool) (X : CProg) :
    ctrmsize (blkMid b ++ X) = ctrmsize X + (if b then 4 else 3) := by
  cases b <;> simp [blkMid, ctrmsize] <;> omega

theorem ctrmsize_midb (X : CProg) : ∀ m : List Bool,
    ctrmsize (m.flatMap blkMid ++ X) = ctrmsize X + (m.map fun b => if b then 4 else 3).sum
  | [] => by simp
  | b :: m => by
    rw [flatMap_cons, append_assoc, ctrmsize_blkMid, ctrmsize_midb X m]; simp; omega

theorem length_cMid (R : ℕ) : ∀ (m : List Bool) (q i : ℕ),
    (cMid R q i m).length = (m.map fun b => if b then 4 else 3).sum
  | [], _, _ => rfl
  | true :: m, q, i => by simp [cMid, length_cMid R m]; omega
  | false :: m, q, i => by simp [cMid, length_cMid R m]; omega

theorem length_cych (hub R : ℕ) : ∀ j, (cych hub R (j + 1)).length = j
  | 0 => rfl
  | j + 1 => by simp [cych, length_cych hub R j]

theorem ctrmsize_mw (hm : mid ≠ []) : ctrmsize (mwProg mid last) = (mwC mid last).length := by
  obtain ⟨j, hj⟩ : ∃ j, mid.length = j + 1 := ⟨mid.length - 1, by have := length_pos_of_ne_nil hm; omega⟩
  rw [mwProg_eq, hj]
  simp only [ctrmsize]
  rw [ctrmsize_midb]
  have hY : ctrmsize (replicate (j + 1) CpStep.Y) = j := ctrmsize_Ys j
  have hb : ctrmsize (blkLast last ++ hubTail (j + 1)) = j + (if last then 5 else 4) := by
    cases last <;> simp [blkLast, hubTail, ctrmsize, hY] <;> omega
  rw [hb]
  simp only [mwC, length_append, length_cons, length_nil, length_cMid, cHub, hj, length_cych]
  cases last <;> simp [cLast] <;> omega

theorem mw_range (hm : mid ≠ []) :
    range (cprsize (mwProg mid last) + cpksize (mwProg mid last)) =
      range (rq mid last + 1) ++ range' (rq mid last + 1) (mid.length + 3) := by
  rw [cprsize_mw, cpksize_mw, range_add]
  simp [range'_eq_map_range, add_comm]

theorem mask_mw (hm : mid ≠ []) (i : ℕ) :
    (cfcontractMask (cfMW mid last)).getD i false = true ↔ i ∈ mwCC mid last := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    show i < ctrmsize (mwProg mid last)
    rw [ctrmsize_mw hm]
    simp only [mwCC, mem_filter, mem_range] at h; exact h.1

theorem mem_mwCC {i : ℕ} : i ∈ mwCC mid last ↔ i < (mwC mid last).length ∧
    SpS mid last (rq mid last + 1) (mid.length + 2)
      ((mwC mid last).getD i (0, 0)).1 ((mwC mid last).getD i (0, 0)).2 := by
  simp [mwCC]

theorem bandL_mw (hm : mid ≠ []) {i p : ℕ} (hi : i < (mwC mid last).length)
    (hp : p < rq mid last + 1 + (mid.length + 3)) :
    (bandL (mwProg mid last) i).getD p false = true ↔
      p = ((mwC mid last).getD i (0, 0)).1 ∨ p = ((mwC mid last).getD i (0, 0)).2 := by
  have hL := ctrmsize_mw (last := last) hm
  have hb := ctrband_eq_band (mwProg mid last) (range (rq mid last + 1))
    (range' (rq mid last + 1) (mid.length + 3))
    (singleMask (ctrmsize (mwProg mid last)) i) (RYH_mw mid last) (mw_isConfig mid last hm).2
    (by rw [← range_add_eq]; exact nodup_range) (by simp [cprsize_mw])
    (by simp [cpksize_mw]) (by rw [length_singleMask])
  rw [ctrE_mw mid last hm, hL] at hb
  rw [bandL, hL, hb]
  simp only [← map_append, ← range_add_eq]
  rw [getD_map_range, if_pos hp, band_single _ _ _ hi]
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h.symm
where
  range_add_eq : range (rq mid last + 1 + (mid.length + 3)) =
      range (rq mid last + 1) ++ range' (rq mid last + 1) (mid.length + 3) := by
    rw [range_add]; simp [range'_eq_map_range, add_comm]

/-- **Every lifted dart of the spider contract runs along a spider edge.** -/
theorem mw_dart (hm : mid ≠ []) {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfMW mid last)) :
    SpS mid last (rq mid last + 1) (mid.length + 2) d.2.1 d.2.2 := by
  obtain ⟨i, hi, hmk, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  have hL : ctrmsize (cfMW mid last).prog = (mwC mid last).length := ctrmsize_mw hm
  have hiC := (mask_mw hm i).mp hmk
  have hcp : (cfMW mid last).prog = mwProg mid last := rfl
  have hb := ctrband_eq_band (mwProg mid last) (range (rq mid last + 1))
    (range' (rq mid last + 1) (mid.length + 3))
    (singleMask (ctrmsize (cfMW mid last).prog) i) (RYH_mw mid last) (mw_isConfig mid last hm).2
    (by rw [← bandL_mw.range_add_eq]; exact nodup_range) (by simp [cprsize_mw])
    (by simp [cpksize_mw]) (by rw [length_singleMask, hcp])
  rw [ctrE_mw mid last hm, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, ← bandL_mw.range_add_eq, length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  have hsp := (mem_mwCC.mp hiC).2
  rcases hbt with h | h <;> rcases hbh with h' | h'
  · exact absurd (h.symm.trans h') hne
  · rw [← h, ← h']; exact hsp
  · rw [← h, ← h']; exact Or.symm hsp
  · exact absurd (h.symm.trans h') hne

end MW
end FourColor

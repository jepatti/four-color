import FourColorGeometry.F7.F7Darts
import FourColorGeometry.Fan.FaceColor

/-! # The contract of F7(n) for EVERY hub degree n = j + 8 (odd and even)

Same forest as `f7CC`: hub spider with feet the odd ring faces `≤ j + 2` and `r_(j+4)` (through
`g`), and the tree `r_(j+5) – v1 – S – {r_(j+7), r_(j+9)}`.  For odd `j` this is reducer C, for
even `j` the JE reducer (one step-3 jump). -/

namespace FourColor

open _root_.List

/-- Contract edge indices (into `f7C j`, the port's `ctrenum` order), any `j`. -/
def f7CJ (j : ℕ) : List ℕ :=
  [0, 6] ++ ((range j).filter (fun t => t % 2 = 0)).map (fun t => 9 + 4 * t) ++
    ((range j).filter (fun t => t % 2 = 0)).map (fun t => 12 + 4 * t) ++
    [4 * j + 15, 4 * j + 16, 4 * j + 19, 4 * j + 22, 4 * j + 28, 4 * j + 30]

theorem mem_f7CJ (j x : ℕ) : x ∈ f7CJ j ↔ (x = 0 ∨ x = 6) ∨
    (∃ t, (t < j ∧ t % 2 = 0) ∧ 9 + 4 * t = x) ∨ (∃ t, (t < j ∧ t % 2 = 0) ∧ 12 + 4 * t = x) ∨
    (x = 4 * j + 15 ∨ x = 4 * j + 16 ∨ x = 4 * j + 19 ∨ x = 4 * j + 22 ∨ x = 4 * j + 28 ∨
      x = 4 * j + 30) := by
  simp [f7CJ, or_assoc]

/-- F7 with hub degree `j + 8` and the uniform reducer as contract. -/
def cfF7J (j : ℕ) : Config := ⟨false, f7CJ j, f7Prog j⟩

theorem cfF7J_prog (j : ℕ) : (cfF7J j).prog = f7Prog j := rfl

theorem sp_of_f7CJ {j i : ℕ} (hi : i ∈ f7CJ j) :
    Sp7 j ((f7C j).getD i (0, 0)).1 ((f7C j).getD i (0, 0)).2 := by
  have hpre : ∀ r, (f7C j).getD (9 + r) (0, 0) =
      (f7BC j (j + 12) 3 (j + 14) 0 (j + 13)).getD r (0, 0) := by
    intro r
    rw [f7C, gD_app_right _ _ _ _ (by simp)]
    simp
  obtain ⟨b, hb⟩ := getD_f7BC_tail (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13)
  have htl : ∀ r, (f7C j).getD (9 + (4 * j + r)) (0, 0) =
      (f7TailC b (3 + j) (j + 14 + j) 0 (j + 13)).getD r (0, 0) := fun r => by rw [hpre, hb]
  rw [mem_f7CJ] at hi
  rcases hi with (rfl | rfl) | ⟨t, ⟨ht, he⟩, rfl⟩ | ⟨t, ⟨ht, he⟩, rfl⟩ |
    (rfl | rfl | rfl | rfl | rfl | rfl)
  · simp [f7C, Sp7]
  · simp [f7C, Sp7]
  · rw [hpre, (getD_f7BC_blk (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13) t ht).1]
    unfold Sp7; omega
  · rw [show 12 + 4 * t = 9 + (4 * t + 3) by omega, hpre,
      (getD_f7BC_blk (0, 0) j (j + 12) 3 (j + 14) 0 (j + 13) t ht).2]
    unfold Sp7; omega
  · rw [show 4 * j + 15 = 9 + (4 * j + 6) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega
  · rw [show 4 * j + 16 = 9 + (4 * j + 7) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega
  · rw [show 4 * j + 19 = 9 + (4 * j + 10) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega
  · rw [show 4 * j + 22 = 9 + (4 * j + 13) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega
  · rw [show 4 * j + 28 = 9 + (4 * j + 19) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega
  · rw [show 4 * j + 30 = 9 + (4 * j + 21) by omega, htl]
    simp only [f7TailC, getD_cons_succ, getD_cons_zero]; unfold Sp7; omega

/-- **Every lifted dart of the F7 contract runs along a contract edge.** -/
theorem f7_dartJ {j : ℕ} {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfF7J j)) :
    SpS7 j d.2.1 d.2.2 := by
  obtain ⟨i, hi, hm, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  have hL : ctrmsize (cfF7J j).prog = (f7C j).length := by
    rw [length_f7C, cfF7J_prog, ctrmsize_f7]
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add] at hm
  have hcp := cfF7J_prog j
  have hb := ctrband_eq_band (f7Prog j) (range (j + 11)) (range' (j + 11) (j + 8))
    (singleMask (ctrmsize (cfF7J j).prog) i) (RYH_f7Prog _) (f7Prog_isConfig j).2
    (by rw [range_append_range']; exact nodup_range) (by simp [cprsize_f7])
    (by simp [cpksize_f7]) (by rw [length_singleMask, hcp])
  rw [ctrE_f7, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, range_append_range', length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  have hsp := sp_of_f7CJ hm.2
  rcases hbt with h | h <;> rcases hbh with h' | h'
  · exact absurd (h.symm.trans h') hne
  · rw [← h, ← h']; exact Or.inl hsp
  · rw [← h, ← h']; exact Or.inr hsp
  · exact absurd (h.symm.trans h') hne


/-- The band of kernel edge `i` of `f7Prog j` is the pair of faces `(f7C j)[i]`. -/
theorem bandL_f7J (j : ℕ) {i p : ℕ} (hi : i < 4 * j + 32) (hp : p < 2 * j + 19) :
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

theorem bandL_f7CJ (j : ℕ) {i : ℕ} (hi : i ∈ f7CJ j) :
    ∃ x y, Sp7 j x y ∧ ∀ p, p < 2 * j + 19 →
      ((bandL (f7Prog j) i).getD p false = true ↔ p = x ∨ p = y) := by
  have hlt : i < 4 * j + 32 := by rw [mem_f7CJ] at hi; omega
  exact ⟨_, _, sp_of_f7CJ hi, fun p hp => bandL_f7J _ hlt hp⟩

theorem mask_f7CJ (j i : ℕ) : (cfcontractMask (cfF7J j)).getD i false = true ↔ i ∈ f7CJ j := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [cfF7J_prog, ctrmsize_f7]; rw [mem_f7CJ] at h; omega

end FourColor

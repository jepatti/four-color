import FourColorGeometry.PG.PGCtr
import FourColorGeometry.PG.PGRows
import FourColorGeometry.MW.MWDarts

/-! # Pentagon wheel with one gap: the spider contract

Ring size `R = j + 4`, wheel faces `w_i = R + i` (`i < j + 2`), hub `R + j + 2`.
Legs: the wheel faces with even index.  Foot of leg `0`: ring name `1`; foot of leg `i ≥ 2`:
ring name `j + 5 - i`.  Contract edges: hub–leg and leg–foot. -/

namespace FourColor
namespace PG

open _root_.List StromquistPort MW

def ft (j i : ℕ) : ℕ := if i = 0 then 1 else j + 5 - i

/-- spider edges, one orientation -/
def SpE (j x y : ℕ) : Prop :=
  j + 4 ≤ y ∧ y < j + 4 + (j + 2) ∧ (y - (j + 4)) % 2 = 0 ∧
    (x = j + 4 + (j + 2) ∨ (x < j + 4 ∧ x = ft j (y - (j + 4))))

instance (j x y : ℕ) : Decidable (SpE j x y) := by unfold SpE; infer_instance

def SpS (j x y : ℕ) : Prop := SpE j x y ∨ SpE j y x

instance (j x y : ℕ) : Decidable (SpS j x y) := by unfold SpS; infer_instance

def pgCC (j : ℕ) : List ℕ :=
  (range (pgC j).length).filter fun t =>
    decide (SpS j ((pgC j).getD t (0, 0)).1 ((pgC j).getD t (0, 0)).2)

/-- **The gap configuration with its spider contract.** -/
def cfPG (j : ℕ) : Config := ⟨false, pgCC j, pgProg j⟩


theorem length_cychz (hub R : ℕ) : ∀ i, (cychz hub R i).length = i
  | 0 => rfl
  | i + 1 => by simp [cychz, length_cychz hub R i]

theorem ctrmsize_pg (j : ℕ) : ctrmsize (pgProg j) = (pgC j).length := by
  have hY : ctrmsize (replicate (j + 1) CpStep.Y) = j := ctrmsize_Ys j
  have ht : ctrmsize ([CpStep.R 1, .Y] ++ hubTail (j + 1)) = j + 4 := by
    simp [hubTail, ctrmsize, hY]
  have e : pgProg j = .H :: .R 1 :: .H :: ((replicate j false).flatMap blkMid ++ ([.R 1, .Y] ++ hubTail (j + 1))) := rfl
  rw [e]; simp only [ctrmsize]
  rw [ctrmsize_midb, ht]
  simp [pgC, pCTail, length_cMid, length_cychz]
  omega

theorem pg_range (j : ℕ) :
    range (cprsize (pgProg j) + cpksize (pgProg j)) = range (j + 4) ++ range' (j + 4) (j + 3) := by
  rw [cprsize_pg, cpksize_pg]; exact range_add_pg j

theorem mask_pg (j i : ℕ) :
    (cfcontractMask (cfPG j)).getD i false = true ↔ i ∈ pgCC j := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    show i < ctrmsize (pgProg j)
    rw [ctrmsize_pg]
    simp only [pgCC, mem_filter, mem_range] at h; exact h.1

theorem mem_pgCC {j i : ℕ} : i ∈ pgCC j ↔ i < (pgC j).length ∧
    SpS j ((pgC j).getD i (0, 0)).1 ((pgC j).getD i (0, 0)).2 := by
  simp [pgCC]

/-- **Every lifted dart of the spider contract runs along a spider edge.** -/
theorem pg_dart (j : ℕ) {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfPG j)) : SpS j d.2.1 d.2.2 := by
  obtain ⟨i, hi, hmk, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  have hL : ctrmsize (cfPG j).prog = (pgC j).length := ctrmsize_pg j
  have hiC := (mask_pg j i).mp hmk
  have hcp : (cfPG j).prog = pgProg j := rfl
  have hb := ctrband_eq_band (pgProg j) (range (j + 4)) (range' (j + 4) (j + 3))
    (singleMask (ctrmsize (cfPG j).prog) i) (RYH_pg j) (pg_isConfig j).2
    (by rw [← range_add_pg]; exact nodup_range) (by simp [cprsize_pg])
    (by simp [cpksize_pg]) (by rw [length_singleMask, hcp])
  rw [ctrE_pg j, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, ← range_add_pg, length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  have hsp := (mem_pgCC.mp hiC).2
  rcases hbt with h | h <;> rcases hbh with h' | h'
  · exact absurd (h.symm.trans h') hne
  · rw [← h, ← h']; exact hsp
  · rw [← h, ← h']; exact Or.symm hsp
  · exact absurd (h.symm.trans h') hne

end PG
end FourColor

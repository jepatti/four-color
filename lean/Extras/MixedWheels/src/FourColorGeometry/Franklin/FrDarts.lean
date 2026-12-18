import FourColorGeometry.Franklin.FrRows
import FourColorGeometry.Fan.FanDarts

/-! # Franklin's contract and its lifted darts, every `n = m + 5`

The contract is a spider at the hub `3m+13` with legs to the kernel faces `2m+8+i`, `i` even,
`i ≤ m+3` (the even sixes, and for odd `m` the five `m+3`); each six leg has its two corners as
feet (`0, 2` for `i = 0`, `R-2i, R-2i+2` otherwise), the five leg has the single foot `4`. -/

namespace FourColor

open _root_.List

/-- Indices (in `frC` order) of the contract edges. -/
def CCF (m x : ℕ) : Prop :=
  x = 1 ∨ x = 2 ∨ (8 ≤ x ∧ x ≤ 4 * m + 9 ∧ (x % 8 = 0 ∨ x % 8 = 1)) ∨
  (m % 2 = 1 ∧ (x = 4 * m + 11 ∨ x = 4 * m + 20)) ∨ x = 4 * m + 19 ∨
  (4 * m + 21 ≤ x ∧ x ≤ 5 * m + 22 ∧ (x + m) % 2 = 1)

instance (m x : ℕ) : Decidable (CCF m x) := by unfold CCF; infer_instance

def frCC (m : ℕ) : List ℕ := (range (5 * m + 23)).filter fun x => decide (CCF m x)

theorem mem_frCC {m x : ℕ} : x ∈ frCC m ↔ CCF m x := by
  simp only [frCC, mem_filter, mem_range, decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · intro h; refine ⟨?_, h⟩; unfold CCF at h; omega

/-- **Franklin's wheel with hub degree `m + 5` and its contract.** -/
def cfFr (m : ℕ) : Config := ⟨false, frCC m, frN m⟩

theorem cfFr_prog (m : ℕ) : (cfFr m).prog = frN m := rfl

/-- The contract edges, as a relation on face names. -/
def SpF (m x y : ℕ) : Prop :=
  (y = 2 * m + 8 ∧ (x = 0 ∨ x = 2)) ∨
  (x < 2 * m + 8 ∧ y % 2 = 0 ∧ 2 * m + 10 ≤ y ∧ y ≤ 3 * m + 10 ∧
    (2 * y + x = 6 * m + 24 ∨ 2 * y + x = 6 * m + 26)) ∨
  (m % 2 = 1 ∧ x = 4 ∧ y = 3 * m + 11) ∨
  (x = 3 * m + 13 ∧ 2 * m + 8 ≤ y ∧ y ≤ 3 * m + 11 ∧ y % 2 = 0)

def SpSF (m x y : ℕ) : Prop := SpF m x y ∨ SpF m y x

theorem SpSF.symm {m x y : ℕ} (h : SpSF m x y) : SpSF m y x := Or.symm h

theorem getD_frBlocksC (m : ℕ) (d : ℕ × ℕ) : ∀ i j t r, t < i → r < 4 →
    (frBlocksC m j i).getD (4 * t + r) d = (frBlkC m (j + t)).getD r d := by
  intro i
  induction i with
  | zero => intros; omega
  | succ i ih =>
    intro j t r ht hr
    rw [frBlocksC]
    rcases t with _ | t
    · rw [getD_eq_getElem?_getD, getElem?_append_left (by simp [frBlkC]; omega), ← getD_eq_getElem?_getD]
      simp
    · rw [gD_app_right _ _ _ _ (by simp [frBlkC]; omega), show 4 * (t + 1) + r - (frBlkC m j).length = 4 * t + r by
        simp [frBlkC]; omega, ih (j + 1) t r (by omega) hr, show j + 1 + t = j + (t + 1) by omega]

theorem getD_frYchC (m : ℕ) (d : ℕ × ℕ) : ∀ j r, r < j →
    (frYchC m (j + 1)).getD r d = (3 * m + 13, 2 * m + 8 + (j - r)) := by
  intro j
  induction j with
  | zero => intros; omega
  | succ j ih =>
    intro r hr
    rcases r with _ | r
    · simp [frYchC, kn]; omega
    · rw [show frYchC m (j + 1 + 1) = (kn m (m + 5), kn m (j + 1)) :: frYchC m (j + 1) from rfl,
        getD_cons_succ, ih r (by omega)]
      simp

theorem length_frHeadC (m : ℕ) : (frHeadC m).length = 7 := rfl

theorem length_frBlocksC (m : ℕ) : ∀ i j, (frBlocksC m j i).length = 4 * i := by
  intro i; induction i with
  | zero => intro j; rfl
  | succ i ih => intro j; simp [frBlocksC, frBlkC, ih]; omega

theorem sp_of_frCC {m i : ℕ} (hi : CCF m i) :
    SpSF m ((frC m).getD i (0, 0)).1 ((frC m).getD i (0, 0)).2 := by
  have hHB : ((frHeadC m ++ frBlocksC m 0 (m + 1)).length) = 4 * m + 11 := by
    simp [length_frHeadC, length_frBlocksC]; omega
  have hhead : ∀ n, n < 7 → (frC m).getD n (0, 0) = (frHeadC m).getD n (0, 0) := by
    intro n hn
    rw [frC, getD_eq_getElem?_getD, append_assoc, getElem?_append_left (by rw [length_frHeadC]; omega),
      ← getD_eq_getElem?_getD]
  have hblk : ∀ t r, t ≤ m → r < 4 → (frC m).getD (7 + (4 * t + r)) (0, 0) = (frBlkC m t).getD r (0, 0) := by
    intro t r ht hr
    rw [frC, getD_eq_getElem?_getD, getElem?_append_left (by rw [hHB]; omega), ← getD_eq_getElem?_getD,
      gD_app_right _ _ _ _ (by rw [length_frHeadC]; omega), length_frHeadC,
      show 7 + (4 * t + r) - 7 = 4 * t + r by omega, getD_frBlocksC m _ _ _ _ _ (by omega) hr, zero_add]
  have htl : ∀ r, (frC m).getD (4 * m + 11 + r) (0, 0) = (frTailC m).getD r (0, 0) := by
    intro r
    rw [frC, gD_app_right _ _ _ _ (by rw [hHB]; omega), hHB, show 4 * m + 11 + r - (4 * m + 11) = r by omega]
  unfold CCF at hi
  rcases hi with rfl | rfl | ⟨h1, h2, h3⟩ | ⟨hm, rfl | rfl⟩ | rfl | ⟨h1, h2, h3⟩
  · rw [hhead 1 (by omega)]; left; simp [frHeadC, SpF, kn]
  · rw [hhead 2 (by omega)]; left; simp [frHeadC, SpF, kn]
  · have ht : (i - 8) / 4 ≤ m := by omega
    rcases h3 with h3 | h3
    · rw [show i = 7 + (4 * ((i - 8) / 4) + 1) by omega, hblk _ _ ht (by omega)]
      left; simp only [frBlkC, getD_cons_succ, getD_cons_zero, kn]
      exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩)
    · rw [show i = 7 + (4 * ((i - 8) / 4) + 2) by omega, hblk _ _ ht (by omega)]
      left; simp only [frBlkC, getD_cons_succ, getD_cons_zero, kn]
      exact Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega, by omega⟩)
  · rw [show 4 * m + 11 = 4 * m + 11 + 0 by omega, htl]
    left; simp only [frTailC, cons_append, getD_cons_zero, kn]
    exact Or.inr (Or.inr (Or.inl ⟨hm, rfl, by omega⟩))
  · rw [show 4 * m + 20 = 4 * m + 11 + 9 by omega, htl]
    right; simp only [frTailC, cons_append, getD_cons_succ, getD_cons_zero, kn]
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))
  · rw [show 4 * m + 19 = 4 * m + 11 + 8 by omega, htl]
    right; simp only [frTailC, cons_append, getD_cons_succ, getD_cons_zero, kn]
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega, by omega⟩))
  · rw [show i = 4 * m + 11 + (10 + (i - 4 * m - 21)) by omega, htl]
    have e : (frTailC m).getD (10 + (i - 4 * m - 21)) (0, 0) = (frYchC m (m + 2 + 1)).getD (i - 4 * m - 21) (0, 0) := by
      rw [frTailC, gD_app_right _ _ _ _ (by simp)]; simp
    rw [e, getD_frYchC m _ (m + 2) _ (by omega)]
    left; exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega, by omega⟩))

/-- **Every lifted dart of Franklin's contract runs along a contract edge.** -/
theorem fr_dart {m : ℕ} {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfFr m)) : SpSF m d.2.1 d.2.2 := by
  obtain ⟨i, hi, hm, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  have hL : ctrmsize (cfFr m).prog = (frC m).length := by
    rw [length_frC, cfFr_prog, ctrmsize_frN]
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add] at hm
  have hcp := cfFr_prog m
  have hb := ctrband_eq_band (frN m) (range (2 * m + 8)) (range' (kn m 0) (m + 6))
    (singleMask (ctrmsize (cfFr m).prog) i) (RYH_frN m) (frN_isConfig m).2
    (by rw [← fr_range]; exact nodup_range) (by simp [cprsize_frN])
    (by simp [cpksize_frN]) (by rw [length_singleMask, hcp])
  rw [ctrE_frN, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, ← fr_range, length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  have hsp := sp_of_frCC (mem_frCC.mp hm.2)
  rcases hbt with h | h <;> rcases hbh with h' | h'
  · exact absurd (h.symm.trans h') hne
  · rw [← h, ← h']; exact hsp
  · rw [← h, ← h']; exact hsp.symm
  · exact absurd (h.symm.trans h') hne

end FourColor

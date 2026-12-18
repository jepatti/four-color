import FourColor.Genred.Fan.CtrFan
import FourColor.Genred.Fan.FanContract
import FourColor.Genred.Fan.FanRows
import FourColor.Lean632.LiftCheckB4

/-! # The lifted darts of the odd fan's contract, every n -/

namespace FourColor

open _root_.List

theorem band_single : ∀ (E : List (ℕ × ℕ)) (i x : ℕ), i < E.length →
    band ((singleMask E.length i).zip E) x = ((E.getD i (0, 0)).1 == x || (E.getD i (0, 0)).2 == x)
  | [], _, _, h => by simp at h
  | e :: E, 0, x, _ => by
    simp only [length_cons, singleMask, zip_cons_cons, band_cons, Bool.true_and, getD_cons_zero]
    have : band ((replicate E.length false).zip E) x = false := by
      simp only [band, any_eq_false]
      intro be hbe
      have := (of_mem_zip hbe).1
      simp [eq_of_mem_replicate this]
    simp [this]
  | e :: E, i + 1, x, h => by
    simp only [length_cons, singleMask, zip_cons_cons, band_cons, Bool.false_and, Bool.false_or,
      getD_cons_succ]
    exact band_single E i x (by simpa using h)

theorem of_mem_liftDarts {cf : Config} {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts cf) :
    ∃ i < ctrmsize cf.prog, (cfcontractMask cf).getD i false = true ∧ d.1 = i ∧
      d.2.1 ≠ d.2.2 ∧
      d.2.1 < ((ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).ring ++
        (ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).kernel).length ∧
      d.2.2 < ((ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).ring ++
        (ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).kernel).length ∧
      ((ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).ring ++
        (ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).kernel).getD d.2.1 false = true ∧
      ((ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).ring ++
        (ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).kernel).getD d.2.2 false = true := by
  unfold liftDarts at hd
  simp only [mem_flatMap, mem_range] at hd
  obtain ⟨i, hi, hd⟩ := hd
  split at hd
  · rename_i hm
    simp only [mem_flatMap, mem_filter, mem_range, mem_map, bne_iff_ne, ne_eq,
      decide_eq_true_eq] at hd
    obtain ⟨t, ⟨ht, hbt⟩, h, ⟨⟨hh, hbh⟩, hne⟩, rfl⟩ := hd
    exact ⟨i, hi, hm, rfl, Ne.symm hne, ht, hh, hbt, hbh⟩
  · simp at hd

theorem getD_ctrmaskRec (cci : List ℕ) : ∀ n j i, (ctrmaskRec cci j n).getD i false =
    (decide (i < n) && decide (j + i ∈ cci)) := by
  intro n; induction n with
  | zero => intro j i; simp [ctrmaskRec]
  | succ n ih =>
    intro j i
    cases i with
    | zero => simp [ctrmaskRec]
    | succ i =>
      simp only [ctrmaskRec, getD_cons_succ, ih]
      simp [show j + 1 + i = j + (i + 1) by omega]

theorem length_ctrFanE (m : ℕ) : (ctrFanE m).length = 4 * m + 19 := by
  simp [ctrFanE, cheadE, ctailE, length_cblocksE]; omega

theorem range_append_range' (a b : ℕ) : range a ++ range' a b = range (a + b) := by
  rw [range_eq_range', range_eq_range']; simpa using (range'_append_1 (s := 0) (m := a) (n := b))

theorem fanOdd_prog (U : ℕ) : (cfFanOdd U).prog = fanProg (2 * U + 1 + 6) := rfl

/-- **Every lifted dart of the odd fan's contract runs along a selected kernel edge.** -/
theorem fan_dart {U : ℕ} {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfFanOdd U)) :
    ∃ i ∈ fanCC U, i < 4 * (2 * U + 1) + 19 ∧ d.1 = i ∧
      ((d.2.1 = ((ctrFanE (2 * U + 1)).getD i (0, 0)).1 ∧
        d.2.2 = ((ctrFanE (2 * U + 1)).getD i (0, 0)).2) ∨
       (d.2.1 = ((ctrFanE (2 * U + 1)).getD i (0, 0)).2 ∧
        d.2.2 = ((ctrFanE (2 * U + 1)).getD i (0, 0)).1)) := by
  obtain ⟨i, hi, hm, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  set m := 2 * U + 1
  have hL : ctrmsize (cfFanOdd U).prog = (ctrFanE m).length := by
    rw [length_ctrFanE, fanOdd_prog, show 2 * U + 1 + 6 = 2 * U + 7 by omega, ctrmsize_fan]; omega
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add] at hm
  have hcp := fanOdd_prog U
  have hb := ctrband_eq_band (fanProg (m + 6)) (range (m + 7)) (range' (m + 7) (m + 5))
    (singleMask (ctrmsize (cfFanOdd U).prog) i) (RYH_fanProg _) (fanProg_isConfig _ (by omega)).2
    (by rw [range_append_range']; exact nodup_range) (by simp [cprsize_fan])
    (by simp [cpksize_fan]) (by rw [length_singleMask, hcp])
  rw [ctrE_fan, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, range_append_range', length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  refine ⟨i, hm.2, by rw [← length_ctrFanE, ← hL]; exact hi, h1, ?_⟩
  rcases hbt with h | h <;> rcases hbh with h' | h' <;> simp_all

theorem getD_cblocksE (m : ℕ) : ∀ i j t, t < i →
    (cblocksE m j i).getD (3 * t + 2) (0, 0) = (4 + j + t, kf m (4 + j + t)) := by
  intro i; induction i with
  | zero => intro j t h; omega
  | succ i ih =>
    intro j t h
    cases t with
    | zero => simp [cblocksE]
    | succ t =>
      simp only [cblocksE, show 3 * (t + 1) + 2 = (3 * t + 2) + 1 + 1 + 1 by omega, getD_cons_succ]
      rw [ih (j + 1) t (by omega)]; simp only [show 4 + (j + 1) + t = 4 + j + (t + 1) by omega]

theorem getD_ctailE (m t : ℕ) (h : t ≤ m) :
    (ctailE m).getD (t + 1) (0, 0) = (kf m 1, kf m (4 + t)) := by
  rw [ctailE, getD_cons_succ, getD_eq_getElem?_getD, getElem?_map, getElem?_range' (by omega : t < m + 1)]
  simp only [Option.map_some, Option.getD_some, kf]
  congr 1; omega

theorem gD_app_left {α : Type*} (l l' : List α) (d : α) (n : ℕ) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp only [getD_eq_getElem?_getD, getElem?_append_left h]

theorem gD_app_right {α : Type*} (l l' : List α) (d : α) (n : ℕ) (h : l.length ≤ n) :
    (l ++ l').getD n d = l'.getD (n - l.length) d := by
  simp only [getD_eq_getElem?_getD, getElem?_append_right h]

/-- The contract edges of the odd fan: a spider centred at the hub, plus a two-edge path. -/
def Sp (U x y : ℕ) : Prop :=
  (x = 0 ∧ y = kf (2 * U + 1) 0) ∨ (x = 2 ∧ y = kf (2 * U + 1) 0) ∨
  (x = 2 * U + 6 ∧ y = kf (2 * U + 1) 2) ∨ (x = kf (2 * U + 1) 2 ∧ y = kf (2 * U + 1) 1) ∨
  (∃ j ≤ U, x = 4 + 2 * j ∧ y = kf (2 * U + 1) (4 + 2 * j)) ∨
  (∃ j ≤ U, x = kf (2 * U + 1) 1 ∧ y = kf (2 * U + 1) (4 + 2 * j))

theorem sp_of_fanCC {U i : ℕ} (hi : i ∈ fanCC U) :
    Sp U ((ctrFanE (2 * U + 1)).getD i (0, 0)).1 ((ctrFanE (2 * U + 1)).getD i (0, 0)).2 := by
  set m := 2 * U + 1 with hm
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
  have tl : ∀ t, t ≤ m → (ctrFanE m).getD (14 + 3 * (m + 1) + (t + 1)) (0, 0) = (kf m 1, kf m (4 + t)) := by
    intro t ht
    rw [ctrFanE, gD_app_right _ _ _ _ (by simp [hA, hB]),
      show (cheadE m ++ cblocksE m 0 (m + 1)).length = 14 + 3 * (m + 1) by simp [hA, hB],
      show 14 + 3 * (m + 1) + (t + 1) - (14 + 3 * (m + 1)) = t + 1 by omega, getD_ctailE _ _ ht]
  rw [mem_fanCC] at hi
  rcases hi with (rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩ | rfl | ⟨j, hj, rfl⟩
  · rw [head 1 (by omega)]; simp [Sp, cheadE, hm]
  · rw [head 2 (by omega)]; simp [Sp, cheadE, hm]
  · rw [head 6 (by omega)]; simp [Sp, cheadE, hm]
  · rw [head 9 (by omega)]; simp [Sp, cheadE, hm]
  · rw [show 16 = 14 + (3 * 0 + 2) from rfl, blk 0 (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, rfl, rfl⟩))))
  · rw [show 22 + 6 * j = 14 + (3 * (2 * (j + 1)) + 2) by omega, blk _ (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j + 1, by omega, by omega, by simp [kf]; omega⟩))))
  · rw [show 6 * U + 21 = 14 + 3 * (m + 1) + (0 + 1) by omega, tl 0 (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, rfl, rfl⟩))))
  · rw [show 6 * U + 23 + 2 * j = 14 + 3 * (m + 1) + (2 * (j + 1) + 1) by omega, tl _ (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j + 1, by omega, rfl, by simp [kf]; omega⟩))))

end FourColor

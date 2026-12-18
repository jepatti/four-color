import FourColorGeometry.H6.H6Near
import FourColorGeometry.Fan.FanDarts
import FourColorGeometry.F7.F7Darts

/-! # The contracts of H6(n), both parities, and their lifted darts

Hub degree `j + 9` (`j ≥ 0`).  Both contracts share a spider at the hub with legs to the run
fives `k_s` for `s ≡ j + 1 (mod 2)`, `s ≤ j + 1`; leg `k_0` has foot `r_1` and leg `k_s`
(`s ≥ 2`) has foot `r_(j+12-s)`.
* odd hub (`j` even, contract O1): plus hub – `c1` – `r_10`, and the tree
  `r_4 – q0 – q1 – q2`, `q0 – r_6`, `q2 – r_8`;
* even hub (`j` odd, contract E2): plus hub – `c3` – `r_9`, hub – `q0` – `r_5`, and `q3 – r_7`.
The index list `h6CC j` was checked against the port's contract search for hubs 9..14. -/

namespace FourColor

open _root_.List

/-- Contract edge indices (into `h6C j`, the port's `ctrenum` order). -/
def h6CC (j : ℕ) : List ℕ :=
  ((range (j + 2)).filter (fun t => t % 2 = 0)).map (3 * ·) ++
  (if j % 2 = 0 then
    [3 * j + 6, 3 * j + 10, 3 * j + 11] ++ ((range j).filter (fun r => r % 2 = 1)).map (3 * j + 15 + ·) ++
      [4 * j + 18, 4 * j + 23, 4 * j + 26, 4 * j + 30, 4 * j + 34]
  else
    [3 * j + 9, 3 * j + 13, 3 * j + 14] ++ ((range j).filter (fun r => r % 2 = 0)).map (3 * j + 15 + ·) ++
      [4 * j + 19, 4 * j + 20, 4 * j + 32])

theorem mem_h6CC (j x : ℕ) : x ∈ h6CC j ↔ (∃ t, (t < j + 2 ∧ t % 2 = 0) ∧ 3 * t = x) ∨
    (j % 2 = 0 ∧ ((x = 3 * j + 6 ∨ x = 3 * j + 10 ∨ x = 3 * j + 11) ∨
      (∃ r, (r < j ∧ r % 2 = 1) ∧ 3 * j + 15 + r = x) ∨
      (x = 4 * j + 18 ∨ x = 4 * j + 23 ∨ x = 4 * j + 26 ∨ x = 4 * j + 30 ∨ x = 4 * j + 34))) ∨
    (j % 2 = 1 ∧ ((x = 3 * j + 9 ∨ x = 3 * j + 13 ∨ x = 3 * j + 14) ∨
      (∃ r, (r < j ∧ r % 2 = 0) ∧ 3 * j + 15 + r = x) ∨
      (x = 4 * j + 19 ∨ x = 4 * j + 20 ∨ x = 4 * j + 32))) := by
  unfold h6CC
  rw [mem_append]
  split_ifs with h
  · simp [h, or_assoc]
  · have h' : j % 2 = 1 := by omega
    simp [h', or_assoc]

/-- H6 with hub degree `j + 9` and its contract (O1 for odd hub, E2 for even hub). -/
def cfH6 (j : ℕ) : Config := ⟨false, h6CC j, h6Prog (j + 2)⟩

theorem cfH6_prog (j : ℕ) : (cfH6 j).prog = h6Prog (j + 2) := rfl

theorem ctrmsize_h6Y : ∀ m, ctrmsize (replicate m CpStep.Y ++ h6Tail) = m + 17 := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [replicate_succ, cons_append]
    cases m with
    | zero => rfl
    | succ m => rw [replicate_succ, cons_append, ctrmsize, ← cons_append, ← replicate_succ, ih]

theorem ctrmsize_h6P (j : ℕ) : ∀ i, ctrmsize (h6P i j) = 3 * i + j + 27 := by
  intro i
  induction i with
  | zero =>
    simp only [h6P, h6Mid, h6Y, cons_append, nil_append, ctrmsize]
    rw [ctrmsize_h6Y]; omega
  | succ i ih => simp only [h6P, ctrmsize, ih]; omega

theorem ctrmsize_h6 (j : ℕ) : ctrmsize (h6Prog (j + 2)) = 4 * j + 35 := by
  rw [h6Prog, ctrmsize_h6P]; omega

theorem length_blkC : ∀ i a b ks s L kn, (blkC i a b ks s L kn).length = 3 * i := by
  intro i
  induction i with
  | zero => intros; rfl
  | succ i ih => intros; simp only [blkC, length_cons, ih]; omega

theorem length_yC (h : ℕ) : ∀ i (l : List ℕ), i + 1 ≤ l.length → (yC h i l).length = i := by
  intro i
  induction i with
  | zero => intros; cases ‹List ℕ› <;> rfl
  | succ i ih =>
    intro l hl
    match l, hl with
    | x :: y :: l, hl => simp only [yC, length_cons]; rw [ih (y :: l) (by simp at hl ⊢; omega)]

theorem length_h6L (j : ℕ) : (h6L j).length = j + 10 := by simp [h6L]

theorem length_h6C (j : ℕ) : (h6C j).length = 4 * j + 35 := by
  have := length_yC (2 * j + 14) (j + 3) (h6L j) (by rw [length_h6L]; omega)
  simp only [h6C, length_append, length_blkC, h6MidC, h6TailC, length_cons, length_nil, this]
  omega

/-- First entry of block `t`. -/
theorem getD_blkC (d : ℕ × ℕ) (s L : ℕ) : ∀ i a b ks kn t, t < i →
    (blkC i a b ks s L kn).getD (3 * t) d =
      (if t = 0 then b else if t = 1 then a else s + L + i + 1 - t, kn + t) := by
  intro i
  induction i with
  | zero => intros; omega
  | succ i ih =>
    intro a b ks kn t ht
    cases t with
    | zero => simp [blkC]
    | succ t =>
      rw [blkC, show 3 * (t + 1) = 3 * t + 1 + 1 + 1 by omega]
      simp only [getD_cons_succ]
      rw [ih _ _ _ _ t (by omega)]
      simp only [Prod.mk.injEq, Nat.add_one_ne_zero, ite_false]
      refine ⟨?_, by omega⟩
      by_cases h0 : t = 0
      · simp [h0]
      · by_cases h1 : t = 1
        · subst h1; simp
        · simp [h0, h1]; omega

theorem getD_yC (d : ℕ × ℕ) (h : ℕ) : ∀ i (l : List ℕ), i + 1 ≤ l.length → ∀ r, r < i →
    (yC h i l).getD r d = (h, l.getD (r + 1) 0) := by
  intro i
  induction i with
  | zero => intros; omega
  | succ i ih =>
    intro l hl r hr
    match l, hl with
    | x :: y :: l, hl =>
      cases r with
      | zero => simp [yC]
      | succ r =>
        simp only [yC, getD_cons_succ]
        rw [ih (y :: l) (by simp at hl ⊢; omega) r (by omega)]
        simp

theorem getD_h6L (j r : ℕ) (hr : r < j) : (h6L j).getD (r + 1) 0 = 2 * j + 10 - r := by
  rw [h6L, cons_append, getD_cons_succ, getD_eq_getElem?_getD, getElem?_append_left (by simp; omega),
    getElem?_append_left (by simp; omega), getElem?_reverse (by simp; omega)]
  rw [getElem?_range' (by simp; omega)]
  simp
  omega

/-- The contract edges, as a relation on face names (orientation as in `h6C`, spokes hub first). -/
def Sp6 (j x y : ℕ) : Prop :=
  (x = 1 ∧ y = j + 11) ∨ (11 ≤ x ∧ x ≤ j + 10 ∧ (x + j) % 2 = 0 ∧ x + y = 2 * j + 23) ∨
  (x = 2 * j + 14 ∧ j + 11 ≤ y ∧ y ≤ 2 * j + 12 ∧ (y + j) % 2 = 1) ∨
  (j % 2 = 0 ∧ ((x = 2 * j + 14 ∧ y = 2 * j + 13) ∨ (x = 10 ∧ y = 2 * j + 13) ∨
    (x = 4 ∧ y = 2 * j + 16) ∨ (x = 2 * j + 16 ∧ y = 2 * j + 17) ∨ (x = 2 * j + 17 ∧ y = 2 * j + 18) ∨
    (x = 2 * j + 16 ∧ y = 6) ∨ (x = 2 * j + 18 ∧ y = 8))) ∨
  (j % 2 = 1 ∧ ((x = 2 * j + 14 ∧ y = 2 * j + 15) ∨ (x = 9 ∧ y = 2 * j + 15) ∨
    (x = 2 * j + 14 ∧ y = 2 * j + 16) ∨ (x = 5 ∧ y = 2 * j + 16) ∨ (x = 2 * j + 19 ∧ y = 7)))

def SpS6 (j x y : ℕ) : Prop := Sp6 j x y ∨ Sp6 j y x

theorem SpS6.symm {j x y : ℕ} (h : SpS6 j x y) : SpS6 j y x := Or.symm h

/-- Close `SpS6 j x y` for explicit names, disjunct by disjunct. -/
macro "sp6" : tactic =>
  `(tactic| (unfold SpS6 Sp6; simp only [and_or_left, or_assoc, true_and, and_true]; (repeat' (first | (apply Or.inl; omega; done) | (apply Or.inr))) <;> omega))

theorem sp_of_h6CC {j i : ℕ} (hi : i ∈ h6CC j) :
    SpS6 j ((h6C j).getD i (0, 0)).1 ((h6C j).getD i (0, 0)).2 := by
  have hyl := length_yC (2 * j + 14) (j + 3) (h6L j) (by rw [length_h6L]; omega)
  have hblk : ∀ n, n < 3 * j + 6 → (h6C j).getD n (0, 0) =
      (blkC (j + 2) 0 1 [] 2 7 (j + 11)).getD n (0, 0) := by
    intro n hn
    rw [h6C, getD_eq_getElem?_getD, getElem?_append_left (by rw [length_blkC]; omega),
      ← getD_eq_getElem?_getD]
  have hmid : ∀ r, (h6C j).getD (3 * j + 6 + r) (0, 0) =
      (h6MidC j ++ (yC (2 * j + 14) (j + 3) (h6L j) ++ h6TailC (2 * j + 14) 4 5 6 7 8 9 (2 * j + 15)
        (2 * j + 16) (2 * j + 17) (2 * j + 18) (2 * j + 19))).getD r (0, 0) := by
    intro r
    rw [h6C, gD_app_right _ _ _ _ (by rw [length_blkC]; omega), length_blkC,
      show 3 * j + 6 + r - 3 * (j + 2) = r by omega]
  have hy : ∀ r, r < j + 3 → (h6C j).getD (3 * j + 15 + r) (0, 0) =
      (yC (2 * j + 14) (j + 3) (h6L j)).getD r (0, 0) := by
    intro r hr
    rw [show 3 * j + 15 + r = 3 * j + 6 + (9 + r) by omega, hmid,
      gD_app_right _ _ _ _ (by simp [h6MidC]), show 9 + r - (h6MidC j).length = r by simp [h6MidC],
      getD_eq_getElem?_getD, getElem?_append_left (by rw [hyl]; omega), ← getD_eq_getElem?_getD]
  have htl : ∀ r, (h6C j).getD (4 * j + 18 + r) (0, 0) =
      (h6TailC (2 * j + 14) 4 5 6 7 8 9 (2 * j + 15) (2 * j + 16) (2 * j + 17) (2 * j + 18)
        (2 * j + 19)).getD r (0, 0) := by
    intro r
    rw [show 4 * j + 18 + r = 3 * j + 6 + (9 + ((j + 3) + r)) by omega, hmid,
      gD_app_right _ _ _ _ (by simp [h6MidC]), show 9 + ((j + 3) + r) - (h6MidC j).length = (j + 3) + r by simp [h6MidC],
      gD_app_right _ _ _ _ (by rw [hyl]; omega), hyl, show j + 3 + r - (j + 3) = r by omega]
  have hyr : ∀ r, r < j → (h6C j).getD (3 * j + 15 + r) (0, 0) = (2 * j + 14, 2 * j + 10 - r) := by
    intro r hr
    rw [hy r (by omega), getD_yC _ _ _ _ (by rw [length_h6L]; omega) r (by omega), getD_h6L j r hr]
  rw [mem_h6CC] at hi
  rcases hi with ⟨t, ⟨ht, he⟩, rfl⟩ | ⟨hj, (rfl | rfl | rfl) | ⟨r, ⟨hr, hro⟩, rfl⟩ | (rfl | rfl | rfl | rfl | rfl)⟩ |
    ⟨hj, (rfl | rfl | rfl) | ⟨r, ⟨hr, hro⟩, rfl⟩ | (rfl | rfl | rfl)⟩
  · rw [hblk _ (by omega), getD_blkC (0, 0) 2 7 (j + 2) 0 1 [] (j + 11) t ht]
    rcases (by omega : t = 0 ∨ 2 ≤ t) with rfl | h2
    · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · rw [if_neg (by omega), if_neg (by omega)]
      exact Or.inl (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
  · rw [show 3 * j + 6 = 3 * j + 6 + 0 by omega, hmid]
    simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ]; sp6
  · rw [show 3 * j + 10 = 3 * j + 6 + (0 + 1 + 1 + 1 + 1) by omega, hmid]
    simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ]; sp6
  · rw [show 3 * j + 11 = 3 * j + 6 + (0 + 1 + 1 + 1 + 1 + 1) by omega, hmid]
    simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ]; sp6
  · rw [hyr r hr]; sp6
  · rw [show 4 * j + 18 = 4 * j + 18 + 0 by omega, htl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ]; sp6
  · rw [show 4 * j + 23 = 4 * j + 18 + (0 + 1 + 1 + 1 + 1 + 1) by omega, htl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ]; sp6
  · rw [show 4 * j + 26 = 4 * j + 18 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, htl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ]; sp6
  · rw [show 4 * j + 30 = 4 * j + 18 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, htl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ]; sp6
  · rw [show 4 * j + 34 = 4 * j + 18 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, htl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ]; sp6
  · rw [show 3 * j + 9 = 3 * j + 6 + (0 + 1 + 1 + 1) by omega, hmid]
    simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ]; sp6
  · rw [show 3 * j + 13 = 3 * j + 6 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, hmid]
    simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ]; sp6
  · rw [show 3 * j + 14 = 3 * j + 6 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, hmid]
    simp only [h6MidC, cons_append, getD_cons_zero, getD_cons_succ]; sp6
  · rw [hyr r hr]; sp6
  · rw [show 4 * j + 19 = 4 * j + 18 + (0 + 1) by omega, htl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ]; sp6
  · rw [show 4 * j + 20 = 4 * j + 18 + (0 + 1 + 1) by omega, htl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ]; sp6
  · rw [show 4 * j + 32 = 4 * j + 18 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) by omega, htl]
    simp only [h6TailC, getD_cons_zero, getD_cons_succ]; sp6

/-- **Every lifted dart of the H6 contract runs along a contract edge.** -/
theorem h6_dart {j : ℕ} {d : ℕ × ℕ × ℕ} (hd : d ∈ liftDarts (cfH6 j)) : SpS6 j d.2.1 d.2.2 := by
  obtain ⟨i, hi, hm, h1, hne, ht, hh, hbt, hbh⟩ := of_mem_liftDarts hd
  have hL : ctrmsize (cfH6 j).prog = (h6C j).length := by
    rw [length_h6C, cfH6_prog, ctrmsize_h6]
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec] at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add] at hm
  have hcp := cfH6_prog j
  have hb := ctrband_eq_band (h6Prog (j + 2)) (range (j + 11)) (range' (j + 11) (j + 9))
    (singleMask (ctrmsize (cfH6 j).prog) i) (RYH_h6Prog _) (h6Prog_isConfig (j + 2)).2
    (by rw [range_append_range']; exact nodup_range) (by simp [cprsize_h6])
    (by simp [cpksize_h6]) (by rw [length_singleMask, hcp])
  rw [ctrE_h6, hL] at hb
  rw [hL] at hbt hbh ht hh; rw [hcp, hb] at hbt hbh ht hh
  simp only [← map_append, range_append_range', length_map, length_range,
    getD_eq_getElem?_getD, getElem?_map, getElem?_range, Option.map_some, Option.getD_some] at hbt hbh ht hh
  rw [getElem?_range ht] at hbt; rw [getElem?_range hh] at hbh
  simp only [Option.map_some, Option.getD_some] at hbt hbh
  rw [band_single _ _ _ (by rw [← hL]; exact hi)] at hbt hbh
  simp only [Bool.or_eq_true, beq_iff_eq] at hbt hbh
  have hsp := sp_of_h6CC hm.2
  rcases hbt with h | h <;> rcases hbh with h' | h'
  · exact absurd (h.symm.trans h') hne
  · rw [← h, ← h']; exact hsp
  · rw [← h, ← h']; exact hsp.symm
  · exact absurd (h.symm.trans h') hne

end FourColor

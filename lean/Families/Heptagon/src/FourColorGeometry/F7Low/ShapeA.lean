import FourColorGeometry.Shape.Link
import FourColorGeometry.F7.F7Nbr
import Mathlib.Tactic.IntervalCases

/-! # Heptagon shape, part A: kernel arities and the face graph of `f7Prog j` (hub `j + 8`), every `j`

Part of `F7Low.ShapeN` (split in three light modules). -/

/-- Prove a disjunction by trying its disjuncts left to right, each by `omega`. -/
syntax "orpick7" : tactic
macro_rules
  | `(tactic| orpick7) => `(tactic| first | (apply Or.inl; orpick7) | (apply Or.inr; orpick7) | omega)

namespace FourColor.F7ShapeN

open _root_.List Shape

theorem karity_H (cp : CProg) : karity (.H :: cp) = ((ringAr cp).getD 1 0 + 1) :: karity cp := rfl
theorem karity_R (n : ℕ) (cp : CProg) : karity (.R n :: cp) = karity cp := rfl
theorem karity_Y (cp : CProg) : karity (.Y :: cp) = karity cp := rfl

/-- The fixed end of the ring list. -/
abbrev T7 : List ℕ := [5, 4, 3, 4, 3, 4, 3]

theorem f7B_ar : ∀ j, ringAr (f7B j) = [3, 3] ++ replicate j 4 ++ T7 ++ [2, j + 7] ∧
    karity (f7B j) = replicate (j + 3) 5 ++ [7, 5]
  | 0 => ⟨by decide, by decide⟩
  | j + 1 => by
    obtain ⟨hr, hk⟩ := f7B_ar j
    have r1 : ringAr (.R (j + 10) :: f7B j) = (j + 7) :: ([3, 3] ++ replicate j 4 ++ T7 ++ [2]) := by
      show (ringAr _).rotate _ = _
      rw [hr, show [3, 3] ++ replicate j 4 ++ T7 ++ [2, j + 7] = ([3, 3] ++ replicate j 4 ++ T7 ++ [2]) ++ [j + 7]
        by simp, rotR (by simp <;> omega)]; rfl
    have r2 : ringAr (.Y :: .R (j + 10) :: f7B j) = (j + 8) :: 2 :: 4 :: (3 :: (replicate j 4 ++ T7 ++ [2])) := by
      show ringArStep _ (ringAr _) = _
      rw [r1]; simp [ringArStep]
    have r3 : ringAr (.R 1 :: .Y :: .R (j + 10) :: f7B j) = 2 :: 4 :: 3 :: (replicate j 4 ++ T7 ++ [2, j + 8]) := by
      show (ringAr _).rotate _ = _
      rw [r2]; simp [rotate_cons_succ]
    have e : f7B (j + 1) = .H :: .R 1 :: .Y :: .R (j + 10) :: f7B j := rfl
    refine ⟨?_, ?_⟩
    · rw [e]; show ringArStep _ (ringAr _) = _
      rw [r3]; simp [ringArStep, replicate_succ]
    · rw [e, karity_H, karity_R, karity_Y, karity_R, hk, r3]; simp [replicate_succ]

/-- **Kernel arities of F7** with hub degree `j + 8`: faces `j + 11, j + 12` pentagons, the hub `j + 13`, then
`j + 3` pentagons, the heptagon `2j + 17`, a pentagon. -/
theorem karity_f7 (j : ℕ) : karity (f7Prog j) = [5, 5, j + 8] ++ replicate (j + 3) 5 ++ [7, 5] := by
  obtain ⟨hr, hk⟩ := f7B_ar j
  have p1 : ringAr (.R (j + 9) :: f7B j) = 2 :: (j + 7) :: ([3, 3] ++ replicate j 4 ++ T7) := by
    show (ringAr _).rotate _ = _
    rw [hr, rotR (by simp <;> omega)]; rfl
  have p2 : ringAr (.H :: .R (j + 9) :: f7B j) = 3 :: 3 :: 4 :: (3 :: (replicate j 4 ++ T7)) := by
    show ringArStep _ (ringAr _) = _
    rw [p1]; simp [ringArStep]
  have p3 : ringAr (.R 1 :: .H :: .R (j + 9) :: f7B j) = 3 :: 4 :: 3 :: (replicate j 4 ++ T7 ++ [3]) := by
    show (ringAr _).rotate _ = _
    rw [p2]; simp [rotate_cons_succ]
  have p4 : ringAr (.H :: .R 1 :: .H :: .R (j + 9) :: f7B j) = (4 :: 3 :: 4 :: (replicate j 4 ++ T7)) ++ [3] := by
    show ringArStep _ (ringAr _) = _
    rw [p3]; simp [ringArStep]
  have p5 : ringAr (.R (j + 10) :: .H :: .R 1 :: .H :: .R (j + 9) :: f7B j) =
      3 :: 4 :: 3 :: 4 :: (replicate j 4 ++ T7) := by
    show (ringAr _).rotate _ = _
    rw [p4, rotR (by simp <;> omega)]; rfl
  have e : f7Prog j = .H :: .R (j + 10) :: .H :: .R 1 :: .H :: .R (j + 9) :: f7B j := rfl
  rw [e, karity_H, karity_R, karity_H, karity_R, karity_H, karity_R, hk, p5, p3, p1]
  rfl

theorem cpr (j : ℕ) : cprsize (f7Prog j) = j + 11 := cprsize_f7 j
theorem cpk (j : ℕ) : cpksize (f7Prog j) = j + 8 := cpksize_f7 j

theorem label_f7 (j x : ℕ) : label (f7Prog j) x =
    if x < j + 11 then 0 else if x = j + 13 then j + 8 else if x = 2 * j + 17 then 7 else
      if x < 2 * j + 19 then 5 else 0 := by
  unfold label
  rw [cpr, karity_f7]
  obtain ⟨k, hk⟩ : ∃ k, x - (j + 11) = k := ⟨_, rfl⟩
  rw [hk]
  split_ifs with h1 h2 h3 h4
  · rfl
  · obtain rfl : k = 2 := by omega
    rfl
  · obtain rfl : k = j + 6 := by omega
    rw [getD_eq_getElem?_getD, getElem?_append_right (by simp <;> omega)]; simp
  · rcases k with _ | _ | _ | k
    · rfl
    · rfl
    · omega
    · rw [getD_eq_getElem?_getD]
      simp only [cons_append, getElem?_cons_succ, nil_append]
      by_cases hk2 : k < j + 3
      · rw [getElem?_append_left (by simp <;> omega), getElem?_replicate, if_pos hk2]; rfl
      · obtain rfl : k = j + 4 := by omega
        rw [getElem?_append_right (by simp <;> omega)]; simp
  · rw [getD_eq_getElem?_getD, getElem?_eq_none (by simp <;> omega)]; rfl

theorem faceEdges_f7 (j : ℕ) : faceEdges (f7Prog j) = f7E j := by
  rw [faceEdges, cpr, cpk, adjE_f7]

theorem adjf_iff {j x y : ℕ} : Shape.adj (faceEdges (f7Prog j)) x y = true ↔ Adj7 j x y := by
  rw [faceEdges_f7]
  simp only [Shape.adj, Adj7, nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor <;> rintro ⟨e, he, h⟩ <;> exact ⟨e, he, by tauto⟩

end FourColor.F7ShapeN

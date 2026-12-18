import FourColorGeometry.Shape.Link
import FourColorGeometry.H6.H6Nbr
import FourColorGeometry.H6.Uniform
import Mathlib.Tactic.IntervalCases

/-! # Hexagon tail shape, part A: kernel arities and the face graph of `h6Prog (j + 2)`, every `j`

Part of `H6ShapeN` (split in three light modules). (`adj` is a tactic keyword after `H6Nbr`, so the graph test is
written `Shape.adj`.) -/

/-- Prove a disjunction by trying its disjuncts left to right, each by `omega`. -/
syntax "orpick6" : tactic
macro_rules
  | `(tactic| orpick6) => `(tactic| first | (apply Or.inl; orpick6) | (apply Or.inr; orpick6) | omega)

namespace FourColor.H6ShapeN

open _root_.List Shape

/-! ### Kernel arities -/

theorem karity_H (cp : CProg) : karity (.H :: cp) = ((ringAr cp).getD 1 0 + 1) :: karity cp := rfl
theorem karity_R (n : ℕ) (cp : CProg) : karity (.R n :: cp) = karity cp := rfl
theorem karity_Y (cp : CProg) : karity (.Y :: cp) = karity cp := rfl

theorem karity_Ys (k : ℕ) (X : CProg) : karity (replicate k CpStep.Y ++ X) = karity X := by
  induction k with
  | zero => rfl
  | succ k ih => rw [replicate_succ, cons_append, karity_Y, ih]

theorem ringAr_Ys (X : CProg) (a b : ℕ) (t : List ℕ) (h : ringAr X = a :: b :: t) :
    ∀ k, ringAr (replicate (k + 1) CpStep.Y ++ X) = (a + k + 1) :: 2 :: (replicate k 3 ++ (b + 1) :: t)
  | 0 => by simp [ringAr, h, ringArStep]
  | k + 1 => by
    rw [replicate_succ, cons_append]
    show ringArStep .Y (ringAr (replicate (k + 1) CpStep.Y ++ X)) = _
    rw [ringAr_Ys X a b t h k]
    simp [ringArStep, replicate_succ] <;> omega

theorem ringAr_tail : ringAr h6Tail = [4, 3, 3, 4, 3, 4, 3, 4] := by decide
theorem karity_tail : karity h6Tail = [6, 5, 5, 6] := by decide

theorem ringAr_h6Y (j : ℕ) :
    ringAr (h6Y (j + 2)) = (j + 7) :: 2 :: (replicate (j + 2) 3 ++ [4, 3, 4, 3, 4, 3, 4]) := by
  rw [h6Y, ringAr_Ys h6Tail 4 3 _ ringAr_tail (j + 2)]
  simp <;> omega

/-- The rest of the ring list in the middle steps. -/
abbrev rst (j : ℕ) : List ℕ := replicate (j + 2) 3 ++ [4, 3, 4, 3, 4]

theorem karity_mid (j : ℕ) :
    ringAr (h6Mid (j + 2)) = 5 :: 3 :: 4 :: (replicate (j + 3) 3 ++ [4, 3, 4, 3, 4]) ∧
      karity (h6Mid (j + 2)) = [5, j + 9, 5, 6, 5, 5, 6] := by
  have r0 : ringAr (h6Y (j + 2)) = ((j + 7) :: 2 :: rst j) ++ [3, 4] := by
    rw [ringAr_h6Y]; simp [rst]
  have r1 : ringAr (.R (j + 2 + 7) :: h6Y (j + 2)) = 3 :: 4 :: (j + 7) :: 2 :: rst j := by
    show (ringAr _).rotate _ = _
    rw [r0, rotR (by simp [rst] <;> omega)]; rfl
  have r2 : ringAr (.H :: .R (j + 2 + 7) :: h6Y (j + 2)) = 4 :: 3 :: (j + 8) :: 2 :: rst j := by
    show ringArStep _ (ringAr _) = _
    rw [r1]; rfl
  have r3 : ringAr (.R 1 :: .H :: .R (j + 2 + 7) :: h6Y (j + 2)) = 3 :: (j + 8) :: 2 :: (rst j ++ [4]) := by
    show (ringAr _).rotate _ = _
    rw [r2]; simp [rotate_cons_succ]
  have r4 : ringAr (.H :: .R 1 :: .H :: .R (j + 2 + 7) :: h6Y (j + 2)) = (4 :: 3 :: 3 :: rst j) ++ [4] := by
    show ringArStep _ (ringAr _) = _
    rw [r3]; rfl
  have r5 : ringAr (.R (j + 2 + 8) :: .H :: .R 1 :: .H :: .R (j + 2 + 7) :: h6Y (j + 2)) =
      4 :: 4 :: 3 :: 3 :: rst j := by
    show (ringAr _).rotate _ = _
    rw [r4, rotR (by simp [rst] <;> omega)]; rfl
  have r6 : ringAr (.H :: .R (j + 2 + 8) :: .H :: .R 1 :: .H :: .R (j + 2 + 7) :: h6Y (j + 2)) =
      5 :: 3 :: 4 :: (replicate (j + 3) 3 ++ [4, 3, 4, 3, 4]) := by
    show ringArStep _ (ringAr _) = _
    rw [r5]; simp [ringArStep, rst, replicate_succ]
  have e : h6Mid (j + 2) = .H :: .R (j + 2 + 8) :: .H :: .R 1 :: .H :: .R (j + 2 + 7) :: h6Y (j + 2) := rfl
  refine ⟨by rw [e, r6], ?_⟩
  rw [e, karity_H, karity_R, karity_H, karity_R, karity_H, karity_R, r5, r3, r1]
  show _ :: _ :: _ :: karity (replicate (j + 2 + 1) CpStep.Y ++ h6Tail) = _
  rw [karity_Ys, karity_tail]; rfl

theorem karity_blocks (j : ℕ) : ∀ i, i ≤ j + 3 → (∃ y t, ringAr (h6P i (j + 2)) =
    y :: 3 :: 4 :: (replicate (j + 3 - i) 3 ++ t)) ∧
      karity (h6P i (j + 2)) = replicate i 5 ++ [5, j + 9, 5, 6, 5, 5, 6] := by
  intro i
  induction i with
  | zero => intro _; exact ⟨⟨5, _, (karity_mid j).1⟩, (karity_mid j).2⟩
  | succ i ih =>
    intro hi
    obtain ⟨⟨y, t, hr⟩, hk⟩ := ih (by omega)
    obtain ⟨k, hk'⟩ : ∃ k, j + 3 - i = k + 1 := ⟨j + 2 - i, by omega⟩
    rw [hk', replicate_succ] at hr
    have hR : ringAr (.R 1 :: h6P i (j + 2)) = 3 :: 4 :: 3 :: (replicate k 3 ++ t ++ [y]) := by
      show (ringAr _).rotate _ = _
      rw [hr]; simp [rotate_cons_succ]
    refine ⟨⟨4, t ++ [y], ?_⟩, ?_⟩
    · show ringArStep _ (ringAr _) = _
      rw [hR, show j + 3 - (i + 1) = k by omega]; simp [ringArStep]
    · show karity (.H :: .R 1 :: h6P i (j + 2)) = _
      rw [karity_H, karity_R, hk, hR, replicate_succ]; rfl

/-- **Kernel arities of the hexagon tail** with hub degree `j + 9`. -/
theorem karity_h6 (j : ℕ) :
    karity (h6Prog (j + 2)) = replicate (j + 3) 5 ++ [j + 9, 5, 6, 5, 5, 6] := by
  rw [h6Prog, (karity_blocks j (j + 2) (by omega)).2, show j + 3 = j + 2 + 1 from rfl, replicate_succ',
    append_assoc]
  simp only [replicate_succ', append_assoc, singleton_append, cons_append, nil_append]

theorem cpr (j : ℕ) : cprsize (h6Prog (j + 2)) = j + 11 := by rw [cprsize_h6]
theorem cpk (j : ℕ) : cpksize (h6Prog (j + 2)) = j + 9 := by rw [cpksize_h6]

theorem label_h6 (j x : ℕ) : label (h6Prog (j + 2)) x =
    if x < j + 11 then 0 else if x < 2 * j + 14 then 5 else [j + 9, 5, 6, 5, 5, 6].getD (x - (2 * j + 14)) 0 := by
  unfold label
  rw [cpr, karity_h6]
  split_ifs with h1 h2
  · rfl
  · rw [getD_eq_getElem?_getD, getElem?_append_left (by simp; omega), getElem?_replicate, if_pos (by omega)]; rfl
  · rw [getD_eq_getElem?_getD, getElem?_append_right (by simp; omega), getD_eq_getElem?_getD, length_replicate,
      show x - (j + 11) - (j + 3) = x - (2 * j + 14) by omega]

/-! ### Adjacency -/

theorem faceEdges_h6 (j : ℕ) : faceEdges (h6Prog (j + 2)) = h6E j := by
  rw [faceEdges, cpr, cpk, adjE_h6]

theorem adjh_iff {j x y : ℕ} : Shape.adj (faceEdges (h6Prog (j + 2))) x y = true ↔ Adj6 j x y := by
  rw [faceEdges_h6]
  simp only [Shape.adj, Adj6, nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor <;> rintro ⟨e, he, h⟩ <;> exact ⟨e, he, by tauto⟩

/-- `FEL6` with its list memberships unfolded, so that `omega` can use it. -/
theorem lin_iff {j u v : ℕ} : Adj6 j u v ↔ FEL6 j u v ∨ FEL6 j v u := adj6_lin

end FourColor.H6ShapeN

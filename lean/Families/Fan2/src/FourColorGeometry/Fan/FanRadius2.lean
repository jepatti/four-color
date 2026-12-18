import FourColorGeometry.Fan.FanProg

/-! # Radius two of the fan kernel, for every n

We evaluate the port's adjacency-mask program `cpadj` symbolically on
`fanProg (m + 6)`: first the faces next to the hub (`A`), then the faces next
to those (`B`), and find every kernel face. -/

namespace FourColor

open _root_.List

theorem rotR' {α : Type*} {P Q : List α} {k : ℕ} (hk : k = P.length) :
    (P ++ Q).rotate k = Q ++ P := by
  subst hk; exact rotate_append_length_eq P Q

theorem rotrMask_eq (c : ℕ) (l : List Bool) (h : c < l.length) :
    rotrMask c l = l.rotate (l.length - c) := by
  simp [rotrMask, Nat.mod_eq_of_lt h]

/-- `A`, tail: the `Y` steps after the blocks. -/
theorem tailA (k : ℕ) :
    cpadj ⟨true :: replicate (k + 2) false, []⟩ (replicate (k + 1) CpStep.Y) =
      ⟨false :: replicate (k + 2) true, []⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cpadj ⟨true :: false :: false :: replicate (k + 1) false, []⟩
      (.Y :: replicate (k + 1) CpStep.Y) = _
    rw [cpadj_Y_of _ _ _ _ _ _ false true (replicate (k + 1) true) [] ih]
    rfl

/-- `B`, tail. -/
theorem tailB (k : ℕ) :
    cpadj ⟨false :: replicate (k + 2) true, []⟩ (replicate (k + 1) CpStep.Y) =
      ⟨replicate (k + 3) true, []⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cpadj ⟨false :: true :: true :: replicate (k + 1) true, []⟩
      (.Y :: replicate (k + 1) CpStep.Y) = _
    rw [cpadj_Y_of _ _ _ _ _ _ true true (replicate (k + 1) true) [] ih]
    rfl

/-- The program after the blocks. -/
def fanRest (m : ℕ) : CProg := .Y :: .R (m + 2) :: replicate (m + 2) CpStep.Y

theorem rest_R_A (m : ℕ) :
    cpadj ⟨false :: false :: true :: replicate (m + 1) false, []⟩
      (.R (m + 2) :: replicate (m + 2) CpStep.Y) =
      ⟨true :: true :: false :: replicate (m + 1) true, []⟩ := by
  rw [cpadj_R]
  have h1 : rotrMask (m + 2) (false :: false :: true :: replicate (m + 1) false) =
      true :: replicate (m + 3) false := by
    rw [rotrMask_eq _ _ (by simp)]
    simp [rotate_cons_succ, replicate_succ']
  rw [h1, tailA (m + 1)]
  have h2 : (false :: replicate (m + 1 + 2) true).rotate (m + 2) =
      true :: true :: false :: replicate (m + 1) true := by
    rw [show false :: replicate (m + 1 + 2) true = (false :: replicate (m + 1) true) ++ [true, true] by
      simp [replicate_add], rotR' (by simp)]
    rfl
  simp only [h2]

theorem rest_A (m : ℕ) :
    cpadj ⟨false :: false :: false :: true :: replicate (m + 1) false, []⟩ (fanRest m) =
      ⟨true :: false :: true :: false :: replicate (m + 1) true, []⟩ := by
  rw [fanRest, cpadj_Y_of _ _ _ _ _ _ _ _ _ _ (rest_R_A m)]
  rfl

theorem rest_R_B (m : ℕ) :
    cpadj ⟨true :: true :: false :: replicate (m + 1) true, []⟩
      (.R (m + 2) :: replicate (m + 2) CpStep.Y) =
      ⟨replicate (m + 4) true, []⟩ := by
  rw [cpadj_R]
  have h1 : rotrMask (m + 2) (true :: true :: false :: replicate (m + 1) true) =
      false :: replicate (m + 3) true := by
    rw [rotrMask_eq _ _ (by simp)]
    simp [rotate_cons_succ, replicate_succ']
  rw [h1, tailB (m + 1)]
  simp [rotate_replicate]

theorem rest_B (m : ℕ) :
    cpadj ⟨true :: false :: true :: false :: replicate (m + 1) true, []⟩ (fanRest m) =
      ⟨replicate (m + 5) true, []⟩ := by
  rw [fanRest, cpadj_Y_of _ _ _ _ _ _ true true (replicate (m + 2) true) [] (rest_R_B m)]
  rfl

theorem cons_replicate_append {α : Type*} (a : α) (j : ℕ) (X : List α) :
    a :: (replicate j a ++ X) = replicate j a ++ a :: X := by
  rw [← cons_append, ← replicate_succ, replicate_succ', append_assoc, singleton_append]

theorem cpadjTail_false (l : List Bool) : cpadjTail false l = l := by
  cases l <;> simp [cpadjTail]

/-- The blocks `[H, R (m + 4)]`. -/
def fanBlocks (m j : ℕ) : CProg := (replicate j [CpStep.H, .R (m + 4)]).flatten

theorem fanBlocks_succ (m j : ℕ) (X : CProg) :
    fanBlocks m (j + 1) ++ X = .H :: .R (m + 4) :: (fanBlocks m j ++ X) := by
  simp [fanBlocks, replicate_succ]

theorem blocks_A (m : ℕ) : ∀ j r, j + r = m + 1 →
    cpadj ⟨replicate (j + 3) false ++ true :: replicate r false, replicate j false⟩
      (fanBlocks m j ++ fanRest m) =
      ⟨true :: (replicate (j + 1) false ++ true :: false :: replicate r true), replicate j true⟩ := by
  intro j
  induction j with
  | zero =>
    intro r hr
    obtain rfl : r = m + 1 := by omega
    exact rest_A m
  | succ j ih =>
    intro r hr
    rw [fanBlocks_succ]
    have hR : cpadj ⟨false :: false :: (replicate (j + 2) false ++ true :: replicate r false),
        replicate j false⟩ (.R (m + 4) :: (fanBlocks m j ++ fanRest m)) =
        ⟨true :: true :: (replicate (j + 1) false ++ true :: false :: replicate r true),
          replicate j true⟩ := by
      rw [cpadj_R]
      have h1 : rotrMask (m + 4) (false :: false :: (replicate (j + 2) false ++
          true :: replicate r false)) = replicate (j + 3) false ++ true :: replicate (r + 1) false := by
        rw [rotrMask_eq _ _ (by simp; omega)]
        simp only [length_cons, length_append, length_replicate]
        rw [show j + 2 + (r + 1) + 1 + 1 - (m + 4) = 1 by omega, rotate_cons_succ, rotate_zero,
          show replicate (j + 3) false = false :: replicate (j + 2) false from rfl]
        simp [replicate_succ']
      rw [h1, ih (r + 1) (by omega)]
      have h2 : (true :: (replicate (j + 1) false ++ true :: false :: replicate (r + 1) true)).rotate
          (m + 4) = true :: true :: (replicate (j + 1) false ++ true :: false :: replicate r true) := by
        rw [show true :: (replicate (j + 1) false ++ true :: false :: replicate (r + 1) true) =
            (true :: (replicate (j + 1) false ++ true :: false :: replicate r true)) ++ [true] by
            simp [replicate_succ'], rotR' (by simp; omega)]
        rfl
      simp only [h2]
    have e : replicate (j + 1 + 3) false ++ true :: replicate r false =
        false :: false :: (replicate (j + 2) false ++ true :: replicate r false) := by
      simp [replicate_succ]
    rw [e, show replicate (j + 1) false = false :: replicate j false from rfl,
      cpadj_H_of _ _ _ _ _ _ _ _ _ _ hR]
    simp [cpadjTail_false, replicate_succ]

theorem blocks_B (m : ℕ) : ∀ j r, j + r = m + 1 →
    cpadj ⟨true :: (replicate (j + 1) false ++ true :: false :: replicate r true), replicate j true⟩
      (fanBlocks m j ++ fanRest m) = ⟨replicate (m + 5) true, replicate j true⟩ := by
  intro j
  induction j with
  | zero =>
    intro r hr
    obtain rfl : r = m + 1 := by omega
    exact rest_B m
  | succ j ih =>
    intro r hr
    rw [fanBlocks_succ]
    have hR : cpadj ⟨true :: true :: (replicate (j + 1) false ++ true :: false :: replicate r true),
        replicate j true⟩ (.R (m + 4) :: (fanBlocks m j ++ fanRest m)) =
        ⟨true :: true :: replicate (m + 3) true, replicate j true⟩ := by
      rw [cpadj_R]
      have h1 : rotrMask (m + 4) (true :: true :: (replicate (j + 1) false ++
          true :: false :: replicate r true)) =
          true :: (replicate (j + 1) false ++ true :: false :: replicate (r + 1) true) := by
        rw [rotrMask_eq _ _ (by simp; omega)]
        simp only [length_cons, length_append, length_replicate]
        rw [show j + 1 + (r + 1 + 1) + 1 + 1 - (m + 4) = 1 by omega]
        simp [replicate_succ']
      rw [h1, ih (r + 1) (by omega)]
      simp only [rotate_replicate]
      simp [replicate_succ]
    have e : true :: (replicate (j + 1 + 1) false ++ true :: false :: replicate r true) =
        true :: false :: (replicate (j + 1) false ++ true :: false :: replicate r true) := by
      simp [replicate_succ]
    rw [e, show replicate (j + 1) true = true :: replicate j true from rfl,
      cpadj_H_of _ _ _ _ _ _ _ _ _ _ hR]
    simp [cpadjTail_false, replicate_succ]

theorem fanProg_eq (m : ℕ) : fanProg (m + 6) =
    .H :: .R 1 :: .H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y ::
      .R (m + 4) :: (fanBlocks m (m + 1) ++ fanRest m) := by
  simp [fanProg, fanBlocks, fanRest, show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega,
    show m + 6 - 5 = m + 1 by omega]

local notation:max "F" k:max => replicate k false
local notation:max "T" k:max => replicate k true

/-- **`A`: the kernel faces next to the hub (kernel face 1) are all the others.** -/
theorem adj_hub (m : ℕ) :
    (cpadj ⟨F (m + 7), false :: true :: F (m + 3)⟩ (fanProg (m + 6))).kernel =
      true :: false :: T (m + 3) := by
  rw [fanProg_eq]
  generalize hQ : fanBlocks m (m + 1) ++ fanRest m = Q
  have a12 : cpadj ⟨true :: F (m + 4), F (m + 1)⟩ (.R (m + 4) :: Q) =
      ⟨false :: true :: (F (m + 2) ++ [true]), T (m + 1)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask (m + 4) (true :: F (m + 4)) = F (m + 4) ++ true :: F 0 := by
      rw [rotrMask_eq _ _ (by simp)]
      simp [show m + 4 + 1 - (m + 4) = 1 by omega, rotate_cons_succ]
    rw [h1, ← hQ, blocks_A m (m + 1) 0 (by omega)]
    have h2 : (true :: (F (m + 1 + 1) ++ true :: false :: T 0)).rotate (m + 4) =
        false :: true :: (F (m + 2) ++ [true]) := by
      rw [show true :: (F (m + 1 + 1) ++ true :: false :: T 0) =
        (true :: (F (m + 2) ++ [true])) ++ [false] by simp, rotR' (by simp)]
      rfl
    dsimp only
    rw [h2]
  have a11 : cpadj ⟨true :: F (m + 5), F (m + 1)⟩ (.Y :: .R (m + 4) :: Q) =
      ⟨false :: true :: true :: (F (m + 2) ++ [true]), T (m + 1)⟩ :=
    cpadj_Y_of _ true false false (F (m + 3)) (F (m + 1)) false true (F (m + 2) ++ [true]) _ a12
  have a10 : cpadj ⟨F (m + 5) ++ [true], F (m + 1)⟩ (.R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨true :: true :: (F (m + 2) ++ [true, false]), T (m + 1)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask 1 (F (m + 5) ++ [true]) = true :: F (m + 5) := by
      rw [rotrMask_eq _ _ (by simp)]
      simp only [length_append, length_replicate, length_singleton,
        show m + 5 + 1 - 1 = m + 5 by omega]
      rw [rotR' (by simp)]; rfl
    rw [h1, a11]
    dsimp only
    rw [rotate_cons_succ, rotate_zero]
    simp
  have a9 : cpadj ⟨F (m + 5) ++ [true], F (m + 2)⟩ (.H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨true :: false :: (F (m + 2) ++ [true, false]), T (m + 2)⟩ :=
    cpadj_H_of _ false false false (F (m + 3) ++ [true]) (F (m + 1)) true true
      (F (m + 2) ++ [true, false]) _ a10
  have a8 : cpadj ⟨false :: true :: F (m + 4), F (m + 2)⟩
      (.R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨true :: false :: true :: false :: F (m + 2), T (m + 2)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask (m + 4) (false :: true :: F (m + 4)) = F (m + 5) ++ [true] := by
      rw [rotrMask_eq _ _ (by simp)]
      simp only [length_cons, length_replicate, show m + 4 + 1 + 1 - (m + 4) = 2 by omega,
        rotate_cons_succ, rotate_zero]
      simp [replicate_succ']
    rw [h1, a9]
    dsimp only
    rw [show true :: false :: (F (m + 2) ++ [true, false]) =
      (true :: false :: F (m + 2)) ++ [true, false] by simp, rotR' (by simp)]
    rfl
  have a7 : cpadj ⟨false :: false :: true :: F (m + 4), F (m + 2)⟩
      (.Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨true :: true :: false :: true :: false :: F (m + 2), T (m + 2)⟩ :=
    cpadj_Y_of _ false false true (F (m + 4)) (F (m + 2)) true false
      (true :: false :: F (m + 2)) _ a8
  have a6 : cpadj ⟨false :: false :: false :: true :: F (m + 3), F (m + 2)⟩
      (.R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨false :: true :: true :: false :: true :: false :: F (m + 1), T (m + 2)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask (m + 6) (false :: false :: false :: true :: F (m + 3)) =
        false :: false :: true :: F (m + 4) := by
      rw [rotrMask_eq _ _ (by simp)]
      simp only [length_cons, length_replicate, show m + 3 + 1 + 1 + 1 + 1 - (m + 6) = 1 by omega,
        rotate_cons_succ, rotate_zero]
      simp [replicate_succ']
    rw [h1, a7]
    dsimp only
    rw [show true :: true :: false :: true :: false :: F (m + 2) =
      (true :: true :: false :: true :: false :: F (m + 1)) ++ [false] by simp [replicate_succ'],
      rotR' (by simp)]
    rfl
  have a5 : cpadj ⟨false :: false :: false :: true :: F (m + 3), F (m + 3)⟩
      (.H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨false :: false :: true :: false :: true :: false :: F (m + 1), T (m + 3)⟩ :=
    cpadj_H_of _ false false false (false :: true :: F (m + 3)) (F (m + 2)) false true
      (true :: false :: true :: false :: F (m + 1)) _ a6
  have a4 : cpadj ⟨false :: true :: F (m + 5), F (m + 3)⟩
      (.R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨true :: false :: true :: false :: (F (m + 1) ++ [false, false]), T (m + 3)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask 2 (false :: true :: F (m + 5)) = false :: false :: false :: true :: F (m + 3) := by
      rw [rotrMask_eq _ _ (by simp)]
      simp only [length_cons, length_replicate, show m + 5 + 1 + 1 - 2 = m + 5 by omega]
      rw [show false :: true :: F (m + 5) = (false :: true :: F (m + 3)) ++ [false, false] by
        simp [replicate_succ'], rotR' (by simp)]
      rfl
    rw [h1, a5]
    dsimp only
    rw [rotate_cons_succ]
    simp [rotate_cons_succ]
  have a3 : cpadj ⟨F (m + 7), true :: F (m + 3)⟩
      (.H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨true :: true :: true :: false :: (F (m + 1) ++ [false, false]), false :: T (m + 3)⟩ :=
    cpadj_H_of _ false false true (F (m + 5)) (F (m + 3)) true false
      (true :: false :: (F (m + 1) ++ [false, false])) _ a4
  have a2 : cpadj ⟨F (m + 7), true :: F (m + 3)⟩
      (.R 1 :: .H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y ::
        .R (m + 4) :: Q) =
      ⟨true :: true :: false :: (F (m + 1) ++ [false, false, true]), false :: T (m + 3)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask 1 (F (m + 7)) = F (m + 7) := by simp [rotrMask, rotate_replicate]
    rw [h1, a3]
    dsimp only
    rw [rotate_cons_succ, rotate_zero]
    simp
  have a1 := cpadj_H_of _ false false false (F (m + 5)) (true :: F (m + 3)) true true
      (false :: (F (m + 1) ++ [false, false, true])) _ a2
  exact congrArg CfMask.kernel a1

/-- **`B`: every kernel face is next to a face next to the hub.** -/
theorem adj_adj_hub (m : ℕ) :
    (cpadj ⟨F (m + 7), true :: false :: T (m + 3)⟩ (fanProg (m + 6))).kernel = T (m + 5) := by
  rw [fanProg_eq]
  generalize hQ : fanBlocks m (m + 1) ++ fanRest m = Q
  have b12 : cpadj ⟨false :: true :: (F (m + 2) ++ [true]), T (m + 1)⟩ (.R (m + 4) :: Q) =
      ⟨true :: true :: T (m + 3), T (m + 1)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask (m + 4) (false :: true :: (F (m + 2) ++ [true])) =
        true :: (F (m + 1 + 1) ++ true :: false :: T 0) := by
      rw [rotrMask_eq _ _ (by simp)]
      simp only [length_cons, length_append, length_replicate, length_singleton,
        show m + 2 + 1 + 1 + 1 - (m + 4) = 1 by omega, rotate_cons_succ, rotate_zero]
      simp
    rw [h1, ← hQ, blocks_B m (m + 1) 0 (by omega)]
    dsimp only
    rw [rotate_replicate]; rfl
  have b11 : cpadj ⟨false :: true :: true :: (F (m + 2) ++ [true]), T (m + 1)⟩
      (.Y :: .R (m + 4) :: Q) = ⟨T (m + 6), T (m + 1)⟩ :=
    cpadj_Y_of _ false true true (F (m + 2) ++ [true]) (T (m + 1)) true true (T (m + 3)) _ b12
  have b10 : cpadj ⟨true :: true :: (F (m + 2) ++ [true, false]), T (m + 1)⟩
      (.R 1 :: .Y :: .R (m + 4) :: Q) = ⟨true :: true :: T (m + 4), T (m + 1)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask 1 (true :: true :: (F (m + 2) ++ [true, false])) =
        false :: true :: true :: (F (m + 2) ++ [true]) := by
      rw [rotrMask_eq _ _ (by simp)]
      simp only [length_cons, length_append, length_replicate, length_singleton, length_nil,
        show m + 2 + (0 + 1 + 1) + 1 + 1 - 1 = m + 5 by omega]
      rw [show true :: true :: (F (m + 2) ++ [true, false]) =
        (true :: true :: (F (m + 2) ++ [true])) ++ [false] by simp, rotR' (by simp)]
      rfl
    rw [h1, b11]
    dsimp only
    rw [rotate_replicate]; rfl
  have b9 : cpadj ⟨true :: false :: (F (m + 2) ++ [true, false]), T (m + 2)⟩
      (.H :: .R 1 :: .Y :: .R (m + 4) :: Q) = ⟨T (m + 6), T (m + 2)⟩ :=
    cpadj_H_of _ true false true (F (m + 2) ++ [true, false]) (T (m + 1)) true true (T (m + 4)) _ b10
  have b8 : cpadj ⟨true :: false :: true :: F (m + 3), T (m + 2)⟩
      (.R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨true :: true :: T (m + 4), T (m + 2)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask (m + 4) (true :: false :: true :: F (m + 3)) =
        true :: false :: (F (m + 2) ++ [true, false]) := by
      rw [rotrMask_eq _ _ (by simp)]
      simp only [length_cons, length_replicate, show m + 3 + 1 + 1 + 1 - (m + 4) = 2 by omega,
        rotate_cons_succ]
      simp [rotate_cons_succ]
      rfl
    rw [h1, b9]
    dsimp only
    rw [rotate_replicate]; rfl
  have b7 : cpadj ⟨true :: false :: false :: true :: F (m + 3), T (m + 2)⟩
      (.Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) = ⟨T (m + 7), T (m + 2)⟩ :=
    cpadj_Y_of _ true false false (true :: F (m + 3)) (T (m + 2)) true true (T (m + 4)) _ b8
  have b6 : cpadj ⟨false :: true :: false :: false :: true :: F (m + 2), T (m + 2)⟩
      (.R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨true :: true :: T (m + 5), T (m + 2)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask (m + 6) (false :: true :: false :: false :: true :: F (m + 2)) =
        true :: false :: false :: true :: F (m + 3) := by
      rw [rotrMask_eq _ _ (by simp)]
      simp only [length_cons, length_replicate, show m + 2 + 1 + 1 + 1 + 1 + 1 - (m + 6) = 1 by omega,
        rotate_cons_succ, rotate_zero]
      simp [replicate_succ']
    rw [h1, b7]
    dsimp only
    rw [rotate_replicate]; rfl
  have b5 : cpadj ⟨false :: false :: false :: false :: true :: F (m + 2), T (m + 3)⟩
      (.H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨T (m + 7), T (m + 3)⟩ :=
    cpadj_H_of _ false false true (false :: false :: true :: F (m + 2)) (T (m + 2)) true true
      (T (m + 5)) _ b6
  have b4 : cpadj ⟨false :: false :: true :: F (m + 4), T (m + 3)⟩
      (.R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨true :: true :: T (m + 5), T (m + 3)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask 2 (false :: false :: true :: F (m + 4)) =
        false :: false :: false :: false :: true :: F (m + 2) := by
      rw [rotrMask_eq _ _ (by simp)]
      simp only [length_cons, length_replicate, show m + 4 + 1 + 1 + 1 - 2 = m + 5 by omega]
      rw [show false :: false :: true :: F (m + 4) = (false :: false :: true :: F (m + 2)) ++
        [false, false] by simp [replicate_succ'], rotR' (by simp)]
      rfl
    rw [h1, b5]
    dsimp only
    rw [rotate_replicate]; rfl
  have b3 : cpadj ⟨false :: false :: true :: F (m + 4), false :: T (m + 3)⟩
      (.H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) =
      ⟨T (m + 7), T (m + 4)⟩ :=
    cpadj_H_of _ false false false (true :: F (m + 4)) (T (m + 3)) true true (T (m + 5)) _ b4
  have b2 : cpadj ⟨false :: true :: F (m + 5), false :: T (m + 3)⟩
      (.R 1 :: .H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y ::
        .R (m + 4) :: Q) = ⟨true :: true :: T (m + 5), T (m + 4)⟩ := by
    rw [cpadj_R]
    have h1 : rotrMask 1 (false :: true :: F (m + 5)) = false :: false :: true :: F (m + 4) := by
      rw [rotrMask_eq _ _ (by simp)]
      simp only [length_cons, length_replicate, show m + 5 + 1 + 1 - 1 = m + 6 by omega]
      rw [show false :: true :: F (m + 5) = (false :: true :: F (m + 4)) ++ [false] by
        simp [replicate_succ'], rotR' (by simp)]
      rfl
    rw [h1, b3]
    dsimp only
    rw [rotate_replicate]; rfl
  have b1 := cpadj_H_of _ false false true (F (m + 5)) (false :: T (m + 3)) true true
      (T (m + 5)) _ b2
  exact congrArg CfMask.kernel b1

end FourColor

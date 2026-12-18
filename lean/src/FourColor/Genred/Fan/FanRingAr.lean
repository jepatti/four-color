import FourColor.Genred.Fan.FanProg
import FourColor.Genred.Fan.RingArity

/-! # The ring arities of the fan, for every n -/

namespace FourColor

open _root_.List

theorem ringAr_append (l₁ l₂ : CProg) : ringAr (l₁ ++ l₂) = l₁.foldr ringArStep (ringAr l₂) := by
  induction l₁ with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, ringAr, ih, List.foldr_cons]

theorem ringAr_replicate_Y (k : ℕ) :
    ringAr (replicate (k + 1) CpStep.Y) = (k + 2) :: 2 :: (replicate k 3 ++ [2]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [replicate_succ, ringAr, ih]
    simp [ringArStep, replicate_succ]

/-- Rotating right by one, as `rotate (length - 1)`. -/
theorem rotate_right_one (l : List ℕ) (x : ℕ) : (l ++ [x]).rotate l.length = x :: l :=
  rotate_append_length_eq l [x]

theorem foldr_blocks (j c : ℕ) (s : List ℕ) :
    (replicate j [CpStep.H, .R c]).flatten.foldr ringArStep s =
      (fun t => ringArStep .H (t.rotate c))^[j] s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [replicate_succ, flatten_cons, foldr_append, ih, Function.iterate_succ_apply']
    rfl


theorem rotR {P Q : List ℕ} {k : ℕ} (hk : k = P.length) : (P ++ Q).rotate k = Q ++ P := by
  subst hk; exact rotate_append_length_eq P Q

/-- One block `R (len - 1); H` in the middle of the run. -/
theorem block_mid (i r : ℕ) :
    ringArStep .H (([4, 3] ++ replicate i 4 ++ [3, 3, i + r + 5, 2] ++ replicate (r + 1) 3).rotate
      ((i + 1) + (r + 1) + 4)) =
      [4, 3] ++ replicate (i + 1) 4 ++ [3, 3, (i + 1) + r + 4, 2] ++ replicate r 3 := by
  rw [replicate_succ', ← append_assoc, rotR (by simp <;> omega)]
  simp [ringArStep, replicate_succ, show i + r + 5 = i + 1 + r + 4 by omega]

theorem blocks_mid (i r M : ℕ) (hM : M = i + r) :
    (fun t => ringArStep .H (t.rotate (M + 5)))^[r]
      ([4, 3] ++ replicate i 4 ++ [3, 3, i + r + 4, 2] ++ replicate r 3) =
      [4, 3] ++ replicate (i + r) 4 ++ [3, 3, i + r + 4, 2] := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    have h1 := block_mid i r
    rw [show i + 1 + (r + 1) + 4 = M + 5 by omega, show i + r + 5 = i + (r + 1) + 4 by omega] at h1
    rw [h1, ih (i + 1) (by omega)]
    simp [show i + 1 + r = i + (r + 1) by omega]

/-- All `m + 1` blocks, from the state after the first `Y` steps. -/
theorem blocks_all (m : ℕ) :
    (fun t => ringArStep .H (t.rotate (m + 4)))^[m + 1] ([4, 2, 3, m + 3, 2] ++ replicate m 3) =
      [3, 3] ++ replicate m 4 ++ [3, 3, m + 3] := by
  rcases m with _ | M
  · rfl
  · rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    -- first block
    have h1 : ringArStep .H (([4, 2, 3, M + 1 + 3, 2] ++ replicate (M + 1) 3).rotate (M + 1 + 4)) =
        [4, 3] ++ replicate 0 4 ++ [3, 3, 0 + M + 4, 2] ++ replicate M 3 := by
      rw [replicate_succ', ← append_assoc, rotR (by simp <;> omega)]
      try simp [ringArStep, show M + 1 + 3 = M + 4 by omega]
    rw [h1, show M + 1 + 4 = M + 5 by omega, blocks_mid 0 M M (by omega)]
    -- last block
    rw [show [4, 3] ++ replicate (0 + M) 4 ++ [3, 3, 0 + M + 4, 2] =
        ([4, 3] ++ replicate M 4 ++ [3, 3, M + 4]) ++ [2] by simp, rotR (by simp <;> omega)]
    simp [ringArStep, replicate_succ, show M + 1 + 3 = M + 4 by omega]

/-- **The ring arities of the fan with hub arity `m + 6`.** -/
theorem ringAr_fanProg (m : ℕ) :
    ringAr (fanProg (m + 6)) = [4, 3] ++ replicate (m + 3) 4 ++ [3, 4] := by
  have e : fanProg (m + 6) =
      [.H, .R 1, .H, .R 2, .H, .R (m + 6), .Y, .R (m + 4), .H, .R 1, .Y, .R (m + 4)] ++
      ((replicate (m + 1) [CpStep.H, .R (m + 4)]).flatten ++
      ([.Y, .R (m + 2)] ++ replicate (m + 2) CpStep.Y)) := by
    simp [fanProg, show m + 6 - 2 = m + 4 by omega, show m + 6 - 4 = m + 2 by omega,
      show m + 6 - 5 = m + 1 by omega]
  rw [e, ringAr_append, ringAr_append, ringAr_append, ringAr_replicate_Y, foldr_blocks]
  have h2 : [CpStep.Y, .R (m + 2)].foldr ringArStep ((m + 1 + 2) :: 2 :: (replicate (m + 1) 3 ++ [2]))
      = [4, 2, 3, m + 3, 2] ++ replicate m 3 := by
    rw [replicate_succ']
    simp only [foldr_cons, foldr_nil]
    rw [show (m + 1 + 2) :: 2 :: (replicate m 3 ++ [3] ++ [2]) =
        ((m + 3) :: 2 :: replicate m 3) ++ [3, 2] by simp, ringArStep,
      rotR (by simp)]
    try rfl
  rw [h2, blocks_all]
  -- the head of the program, right to left
  simp only [foldr_cons, foldr_nil]
  have s1 : ringArStep (.R (m + 4)) ([3, 3] ++ replicate m 4 ++ [3, 3, m + 3]) =
      (m + 3) :: ([3, 3] ++ replicate m 4 ++ [3, 3]) := by
    show (_ : List ℕ).rotate _ = _
    rw [show [3, 3] ++ replicate m 4 ++ [3, 3, m + 3] = ([3, 3] ++ replicate m 4 ++ [3, 3]) ++
      [m + 3] by simp, rotR (by simp <;> omega)]
    rfl
  have s2 : ringArStep .Y ((m + 3) :: ([3, 3] ++ replicate m 4 ++ [3, 3])) =
      (m + 4) :: 2 :: 4 :: 3 :: (replicate m 4 ++ [3, 3]) := by
    simp [ringArStep]
  have s3 : ringArStep (.R 1) ((m + 4) :: 2 :: 4 :: 3 :: (replicate m 4 ++ [3, 3])) =
      2 :: 4 :: 3 :: (replicate m 4 ++ [3, 3, m + 4]) := by
    simp only [ringArStep]
    simp [rotate_cons_succ]
  have s4 : ringArStep .H (2 :: 4 :: 3 :: (replicate m 4 ++ [3, 3, m + 4])) =
      ([3, 3, 4] ++ replicate m 4 ++ [3]) ++ [3, m + 4] := by
    simp [ringArStep]
  have s5 : ringArStep (.R (m + 4)) (([3, 3, 4] ++ replicate m 4 ++ [3]) ++ [3, m + 4]) =
      3 :: (m + 4) :: ([3, 3, 4] ++ replicate m 4 ++ [3]) := by
    show (_ : List ℕ).rotate _ = _
    rw [rotR (by simp <;> omega)]
    rfl
  have s6 : ringArStep .Y (3 :: (m + 4) :: ([3, 3, 4] ++ replicate m 4 ++ [3])) =
      ([4, 2, m + 5, 3, 3, 4] ++ replicate m 4) ++ [3] := by
    simp [ringArStep]
  have s7 : ringArStep (.R (m + 6)) (([4, 2, m + 5, 3, 3, 4] ++ replicate m 4) ++ [3]) =
      3 :: 4 :: 2 :: (m + 5) :: 3 :: 3 :: 4 :: replicate m 4 := by
    show (_ : List ℕ).rotate _ = _
    rw [rotR (by simp <;> omega)]
    rfl
  have s8 : ringArStep .H (3 :: 4 :: 2 :: (m + 5) :: 3 :: 3 :: 4 :: replicate m 4) =
      4 :: 3 :: 3 :: (m + 5) :: 3 :: 3 :: 4 :: replicate m 4 := by
    simp [ringArStep]
  have s9 : ringArStep (.R 2) (4 :: 3 :: 3 :: (m + 5) :: 3 :: 3 :: 4 :: replicate m 4) =
      3 :: (m + 5) :: 3 :: 3 :: 4 :: (replicate m 4 ++ [4, 3]) := by
    simp only [ringArStep]
    simp [rotate_cons_succ]
  have s10 : ringArStep .H (3 :: (m + 5) :: 3 :: 3 :: 4 :: (replicate m 4 ++ [4, 3])) =
      4 :: 3 :: 4 :: 3 :: 4 :: (replicate m 4 ++ [4, 3]) := by
    simp [ringArStep]
  have s11 : ringArStep (.R 1) (4 :: 3 :: 4 :: 3 :: 4 :: (replicate m 4 ++ [4, 3])) =
      3 :: 4 :: 3 :: 4 :: (replicate m 4 ++ [4, 3, 4]) := by
    simp only [ringArStep]
    simp [rotate_cons_succ]
  rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]
  simp only [ringArStep, replicate_succ, cons_append, append_assoc, singleton_append]
  have : replicate m 4 ++ [4] = 4 :: replicate m 4 := by
    rw [← replicate_succ', replicate_succ]
  have h2 : replicate m 4 ++ [4, 3, 4] = 4 :: (replicate m 4 ++ [3, 4]) := by
    rw [show ([4, 3, 4] : List ℕ) = [4] ++ [3, 4] from rfl, ← append_assoc, this, cons_append]
  rw [h2]; rfl

end FourColor

#print axioms FourColor.ringAr_fanProg

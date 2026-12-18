import FourColorGeometry.Fan.RingArity
import FourColorGeometry.Fan.FanRingAr

/-!
# The construction program of the hexagon-tail family H6(n), every n ≥ 7

H6(n) (RSST 8, 38, 344, 583 for n = 6..9): a hub of degree `n` with a run of `n - 4` pentagons,
three ring countries and a hexagon.  `h6Prog j` builds the member with hub degree `n = j + 7`
(ring size `j + 9`).  Programs are read right to left: `h6Tail` first, then `j + 1` steps `Y`,
then the middle block, then `j` blocks `[H, R 1]`.
(Cross-checked against canonical forms for n = 7..12.)
-/

namespace FourColor

open _root_.List

def h6Tail : CProg :=
  [.H, .R 1, .H, .R 1, .H, .R 7, .H, .R 6, .Y, .R 1, .Y, .Y, .Y, .R 1, .Y, .R 1, .Y]

/-- `Y^(j+1)` then the tail. -/
def h6Y (j : ℕ) : CProg := replicate (j + 1) .Y ++ h6Tail

def h6Mid (j : ℕ) : CProg := [.H, .R (j + 8), .H, .R 1, .H, .R (j + 7)] ++ h6Y j

/-- `i` blocks `[H, R 1]` in front of the middle block for hub `j + 7`. -/
def h6P : ℕ → ℕ → CProg
  | 0, j => h6Mid j
  | i + 1, j => .H :: .R 1 :: h6P i j

def h6Prog (j : ℕ) : CProg := h6P j j

end FourColor

namespace FourColor
open _root_.List

theorem h6Y_steps (j : ℕ) : ∀ s ∈ h6Y j, s.IsConfig := by
  intro s hs
  simp only [h6Y, h6Tail, mem_append, mem_replicate, mem_cons, not_mem_nil, or_false] at hs
  rcases hs with ⟨-, rfl⟩ | hs
  · trivial
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> trivial

theorem h6Mid_steps (j : ℕ) : ∀ s ∈ h6Mid j, s.IsConfig := by
  intro s hs
  simp only [h6Mid, mem_append, mem_cons, not_mem_nil, or_false] at hs
  rcases hs with (rfl | rfl | rfl | rfl | rfl | rfl) | hs
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · exact h6Y_steps j s hs

theorem h6P_steps (j : ℕ) : ∀ i, ∀ s ∈ h6P i j, s.IsConfig := by
  intro i
  induction i with
  | zero => exact h6Mid_steps j
  | succ i ih =>
    intro s hs
    simp only [h6P, mem_cons] at hs
    rcases hs with rfl | rfl | hs
    · trivial
    · trivial
    · exact ih s hs

theorem h6P_eq (j : ℕ) : ∀ i, ∃ L, h6P i j = L ++ h6Tail := by
  intro i
  induction i with
  | zero => exact ⟨[.H, .R (j + 8), .H, .R 1, .H, .R (j + 7)] ++ replicate (j + 1) .Y, by
      simp [h6P, h6Mid, h6Y]⟩
  | succ i ih =>
    obtain ⟨L, hL⟩ := ih
    exact ⟨.H :: .R 1 :: L, by simp [h6P, hL]⟩

theorem h6P_last (i j : ℕ) : (h6P i j).getLast? = some .Y := by
  obtain ⟨L, hL⟩ := h6P_eq j i
  rw [hL, getLast?_append]
  simp [h6Tail]

theorem rep_cons_comm (j x : ℕ) (X : List ℕ) : x :: (replicate j x ++ X) = replicate j x ++ x :: X := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [replicate_succ, cons_append, ih]

theorem h6Prog_isConfig (j : ℕ) : ConfigProg (h6Prog j) := ⟨h6P_steps j j, h6P_last j j⟩

/-! ### Ring arities -/

theorem ringAr_h6Y (j : ℕ) :
    ringAr (h6Y j) = [j + 5, 2] ++ replicate j 3 ++ [4, 3, 4, 3, 4, 3, 4] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : h6Y (j + 1) = .Y :: h6Y j := by simp [h6Y, replicate_succ]
    rw [e, ringAr, ih]
    simp [ringArStep, replicate_succ]

theorem ringAr_h6Mid (j : ℕ) :
    ringAr (h6Mid j) = [5, 3, 4] ++ replicate (j + 1) 3 ++ [4, 3, 4, 3, 4] := by
  rw [h6Mid, ringAr_append, ringAr_h6Y]
  simp only [foldr_cons, foldr_nil]
  have s1 : ringArStep (.R (j + 7)) ([j + 5, 2] ++ replicate j 3 ++ [4, 3, 4, 3, 4, 3, 4]) =
      [3, 4] ++ ([j + 5, 2] ++ replicate j 3 ++ [4, 3, 4, 3, 4]) := by
    show (_ : List ℕ).rotate _ = _
    rw [show [j + 5, 2] ++ replicate j 3 ++ [4, 3, 4, 3, 4, 3, 4] =
      ([j + 5, 2] ++ replicate j 3 ++ [4, 3, 4, 3, 4]) ++ [3, 4] by simp,
      rotR (by simp)]
  have s2 : ringArStep .H ([3, 4] ++ ([j + 5, 2] ++ replicate j 3 ++ [4, 3, 4, 3, 4])) =
      [4, 3, j + 6, 2] ++ replicate j 3 ++ [4, 3, 4, 3, 4] := by
    simp [ringArStep]
  have s3 : ringArStep (.R 1) ([4, 3, j + 6, 2] ++ replicate j 3 ++ [4, 3, 4, 3, 4]) =
      [3, j + 6, 2] ++ replicate j 3 ++ [4, 3, 4, 3, 4, 4] := by
    simp only [ringArStep]
    simp [rotate_cons_succ]
  have s4 : ringArStep .H ([3, j + 6, 2] ++ replicate j 3 ++ [4, 3, 4, 3, 4, 4]) =
      ([4, 3, 3] ++ replicate j 3 ++ [4, 3, 4, 3, 4]) ++ [4] := by
    simp [ringArStep]
  have s5 : ringArStep (.R (j + 8)) (([4, 3, 3] ++ replicate j 3 ++ [4, 3, 4, 3, 4]) ++ [4]) =
      4 :: ([4, 3, 3] ++ replicate j 3 ++ [4, 3, 4, 3, 4]) := by
    show (_ : List ℕ).rotate _ = _
    rw [rotR (by simp)]
    rfl
  rw [s1, s2, s3, s4, s5, replicate_succ]
  rfl

theorem ringAr_h6P : ∀ i d : ℕ,
    ringAr (h6P (i + 1) (i + d)) = [4, 3, 4] ++ replicate d 3 ++ [4, 3, 4, 3, 4, 5] ++ replicate i 4 := by
  intro i
  induction i with
  | zero =>
    intro d
    rw [h6P, h6P, ringAr, ringAr, show 0 + d = d by omega, ringAr_h6Mid]
    have s1 : ringArStep (.R 1) ([5, 3, 4] ++ replicate (d + 1) 3 ++ [4, 3, 4, 3, 4]) =
        [3, 4] ++ replicate (d + 1) 3 ++ [4, 3, 4, 3, 4, 5] := by
      simp only [ringArStep]
      simp [rotate_cons_succ]
    rw [s1]
    simp [ringArStep, replicate_succ]
  | succ i ih =>
    intro d
    have e : h6P (i + 1 + 1) (i + 1 + d) = .H :: .R 1 :: h6P (i + 1) (i + (d + 1)) := by
      rw [show i + 1 + d = i + (d + 1) by omega]; rfl
    rw [e, ringAr, ringAr, ih (d + 1)]
    have s1 : ringArStep (.R 1) ([4, 3, 4] ++ replicate (d + 1) 3 ++ [4, 3, 4, 3, 4, 5] ++ replicate i 4) =
        [3, 4] ++ replicate (d + 1) 3 ++ [4, 3, 4, 3, 4, 5] ++ replicate i 4 ++ [4] := by
      simp only [ringArStep]
      simp [rotate_cons_succ]
    rw [s1]
    simp [ringArStep, replicate_succ]
    rw [← replicate_succ', replicate_succ]

theorem ringAr_h6Prog_zero : ringAr (h6Prog 0) = [5, 3, 4, 3, 4, 3, 4, 3, 4] := rfl

theorem ringAr_h6Prog_succ (i : ℕ) :
    ringAr (h6Prog (i + 1)) = [4, 3, 4, 3, 4, 3, 4, 3, 4, 5] ++ replicate i 4 := by
  have := ringAr_h6P i 1
  rw [show i + 1 = i + 1 by rfl] at this
  simpa [h6Prog] using this

theorem h6_ringAr (j : ℕ) : ∀ a ∈ ringAr (h6Prog j), 3 ≤ a ∧ a ≤ 6 := by
  intro a ha
  cases j with
  | zero => rw [ringAr_h6Prog_zero] at ha; simp at ha; omega
  | succ i =>
    rw [ringAr_h6Prog_succ] at ha
    simp only [mem_append, mem_cons, mem_replicate, not_mem_nil, or_false] at ha
    omega

end FourColor

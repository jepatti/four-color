import FourColorGeometry.Fan.RingArity
import FourColorGeometry.Fan.FanRingAr

/-!
# The construction program of the heptagon family F7(n), every n ≥ 8

F7(n): a hub of degree `n` with `n - 5` consecutive pentagons `f₁ … f_{n-5}`, a pentagon `g`,
a heptagon `S`, and two more pentagons `v1`, `v4` (family 24, 27, 113, 405 of the 633).
`f7Prog j` builds the member with hub degree `j + 8`.  Programs are read right to left: the
constant tail `f7Tail` is built first, then one block `[H, R 1, Y, R v]` per extra pentagon.
-/

namespace FourColor

open _root_.List

/-- The constant part, built first. -/
def f7Tail : CProg :=
  [.H, .R 1, .Y, .R 2, .Y, .R 8, .H, .R 8, .H, .R 1, .H, .R 8, .H, .R 8, .Y, .Y, .R 1, .Y, .Y, .Y,
   .R 1, .Y, .R 1, .Y]

/-- The tail with `j` blocks, each adding one pentagon round the hub. -/
def f7B : ℕ → CProg
  | 0 => f7Tail
  | j + 1 => [.H, .R 1, .Y, .R (j + 10)] ++ f7B j

/-- The program of F7 with hub degree `j + 8`. -/
def f7Prog (j : ℕ) : CProg := [.H, .R (j + 10), .H, .R 1, .H, .R (j + 9)] ++ f7B j

theorem f7B_steps (j : ℕ) : ∀ s ∈ f7B j, s.IsConfig := by
  induction j with
  | zero => intro s hs; simp only [f7B, f7Tail, mem_cons, not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  | succ j ih =>
    intro s hs
    simp only [f7B, mem_append, mem_cons, not_mem_nil, or_false] at hs
    rcases hs with (rfl | rfl | rfl | rfl) | hs
    · trivial
    · trivial
    · trivial
    · trivial
    · exact ih s hs

theorem f7B_ne_nil (j : ℕ) : f7B j ≠ [] := by
  cases j <;> simp [f7B, f7Tail]

theorem f7B_last (j : ℕ) : (f7B j).getLast? = some .Y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [f7B, getLast?_append_of_ne_nil _ (f7B_ne_nil j), ih]

theorem f7B_isConfig (j : ℕ) : ConfigProg (f7B j) := ⟨f7B_steps j, f7B_last j⟩

theorem f7Prog_isConfig (j : ℕ) : ConfigProg (f7Prog j) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [f7Prog, mem_append, mem_cons, not_mem_nil, or_false] at hs
    rcases hs with (rfl | rfl | rfl | rfl | rfl | rfl) | hs
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · exact f7B_steps j s hs
  · rw [f7Prog, getLast?_append_of_ne_nil _ (f7B_ne_nil j), f7B_last]

/-! ### Ring arities -/

theorem ringAr_f7B (j : ℕ) :
    ringAr (f7B j) = [3, 3] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 2, j + 7] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [f7B, ringAr_append, ih]
    simp only [foldr_cons, foldr_nil]
    have s1 : ringArStep (.R (j + 10)) ([3, 3] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 2, j + 7]) =
        (j + 7) :: ([3, 3] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 2]) := by
      show (_ : List ℕ).rotate _ = _
      rw [show [3, 3] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 2, j + 7] =
        ([3, 3] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 2]) ++ [j + 7] by simp,
        rotR (by simp <;> omega)]
      rfl
    have s2 : ringArStep .Y ((j + 7) :: ([3, 3] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 2])) =
        (j + 8) :: 2 :: 4 :: 3 :: (replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 2]) := by
      simp [ringArStep]
    have s3 : ringArStep (.R 1) ((j + 8) :: 2 :: 4 :: 3 :: (replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 2])) =
        2 :: 4 :: 3 :: (replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 2, j + 8]) := by
      simp only [ringArStep]
      simp [rotate_cons_succ]
    rw [s1, s2, s3]
    simp [ringArStep, replicate_succ]

theorem ringAr_f7Prog (j : ℕ) :
    ringAr (f7Prog j) = [4, 3, 4, 4] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3] := by
  rw [f7Prog, ringAr_append, ringAr_f7B]
  simp only [foldr_cons, foldr_nil]
  have s1 : ringArStep (.R (j + 9)) ([3, 3] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 2, j + 7]) =
      [2, j + 7] ++ ([3, 3] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3]) := by
    show (_ : List ℕ).rotate _ = _
    rw [show [3, 3] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 2, j + 7] =
      ([3, 3] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3]) ++ [2, j + 7] by simp,
      rotR (by simp <;> omega)]
  have s2 : ringArStep .H ([2, j + 7] ++ ([3, 3] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3])) =
      3 :: 3 :: 4 :: 3 :: (replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3]) := by
    simp [ringArStep]
  have s3 : ringArStep (.R 1) (3 :: 3 :: 4 :: 3 :: (replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3])) =
      3 :: 4 :: 3 :: (replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 3]) := by
    simp only [ringArStep]
    simp [rotate_cons_succ]
  have s4 : ringArStep .H (3 :: 4 :: 3 :: (replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3, 3])) =
      ([4, 3, 4] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4]) ++ [3, 3] := by
    simp [ringArStep]
  have s5 : ringArStep (.R (j + 10)) (([4, 3, 4] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4]) ++ [3, 3]) =
      3 :: 4 :: 3 :: 4 :: (replicate j 4 ++ [5, 4, 3, 4, 3, 4, 3]) := by
    show (_ : List ℕ).rotate _ = _
    rw [show ([4, 3, 4] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4]) ++ [3, 3] =
      ([4, 3, 4] ++ replicate j 4 ++ [5, 4, 3, 4, 3, 4] ++ [3]) ++ [3] by simp,
      rotR (by simp <;> omega)]
    simp
  rw [s1, s2, s3, s4, s5]
  simp [ringArStep]

theorem f7_ringAr (j : ℕ) : ∀ a ∈ ringAr (f7Prog j), 3 ≤ a ∧ a ≤ 6 := by
  intro a ha
  rw [ringAr_f7Prog] at ha
  simp only [mem_append, mem_cons, mem_replicate, not_mem_nil, or_false] at ha
  omega

end FourColor

import FourColorGeometry.F7.F7Prog
import FourColorGeometry.Fan.FanEdges

/-! # The face-adjacency edge list of F7, every hub degree `j + 8`

Positions (`R = j + 11`): ring `0 .. R - 1` in `cpring` order = `p₀ … p_{k+1} t₀ … t₅` (`k = j + 3`);
kernel `f₁ = R`, `f₂ = R + 1`, hub `R + 2`, `f_i = R + i` (`3 ≤ i ≤ k`), `g = R + k + 1`, `v1`, `S`, `v4`.
`adjE_f7M` evaluates the edge fold of `f7Prog j` in closed form. -/

namespace FourColor

open _root_.List

/-- The edges of the block part `f7B i` started from ring head `a`, ring names from `c`, kernel names
from `d`, hub `hh` (the base case is the constant tail). -/
def blkE (hh : ℕ) : ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | a, c, d, 0 =>
    [(c, a), (c, d), (c, c + 1), (a, hh), (a, d), (0, c + 7), (0, hh), (d, hh), (d, d + 1),
     (d, c + 1), (c + 1, d + 1), (c + 1, d + 2), (c + 1, c + 2), (d + 1, hh), (d + 1, d + 3),
     (d + 1, d + 2), (d + 2, d + 3), (d + 2, d + 4), (d + 2, c + 2), (c + 2, d + 4), (c + 2, c + 3),
     (c + 3, d + 4), (c + 3, c + 4), (d + 4, d + 3), (d + 4, c + 4), (c + 4, d + 3), (c + 4, c + 5),
     (c + 5, d + 3), (c + 5, c + 6), (d + 3, hh), (d + 3, c + 6), (hh, c + 7), (hh, c + 6),
     (c + 7, c + 6)]
  | a, c, d, i + 1 => (c, a) :: (c, d) :: (c, c + 1) :: (a, hh) :: (a, d) :: blkE hh d (c + 1) (d + 1) i

theorem adjE_tail (hh a c d : ℕ) :
    adjE f7Tail (a :: (range' c 8 ++ [0, hh])) (range' d 5) = blkE hh a c d 0 := by
  simp only [range'_succ, range'_zero]
  rfl

theorem rotrL_one_concat (x : ℕ) (l : List ℕ) (z : ℕ) : rotrL 1 (x :: l ++ [z]) = z :: x :: l := by
  rw [rotrL_eq _ _ (by simp), show (x :: l ++ [z]).length - 1 = (x :: l).length by simp,
    rotR' (P := x :: l) rfl]; rfl

theorem adjE_f7BM : ∀ i (hh a c d : ℕ),
    adjE (f7B i) (a :: (range' c (i + 8) ++ [0, hh])) (range' d (i + 5)) = blkE hh a c d i := by
  intro i
  induction i with
  | zero => intro hh a c d; exact adjE_tail hh a c d
  | succ i ih =>
    intro hh a c d
    rw [f7B, range'_succ, range'_succ]
    show (c, a) :: (c, d) :: (c, (range' (c + 1) (i + 8) ++ [0, hh]).headD a) ::
      adjE (.R 1 :: .Y :: .R (i + 10) :: f7B i) (a :: d :: (range' (c + 1) (i + 8) ++ [0, hh]))
        (range' (d + 1) (i + 5)) = _
    have hh1 : (range' (c + 1) (i + 8) ++ [0, hh]).headD a = c + 1 := by
      rw [show i + 8 = (i + 7) + 1 by omega, range'_succ]; rfl
    rw [hh1]
    have r1 : rotrL 1 (a :: d :: (range' (c + 1) (i + 8) ++ [0, hh])) =
        hh :: a :: d :: (range' (c + 1) (i + 8) ++ [0]) := by
      rw [show a :: d :: (range' (c + 1) (i + 8) ++ [0, hh]) =
        (a :: d :: (range' (c + 1) (i + 8) ++ [0])) ++ [hh] by simp, rotrL_one_concat]
    show _ = _ :: _ :: _ :: (a, hh) :: (a, d) :: _
    congr 3
    show adjE (.Y :: .R (i + 10) :: f7B i) (rotrL 1 _) _ = _
    rw [r1]
    show (a, hh) :: (a, d) :: adjE (.R (i + 10) :: f7B i) (hh :: d :: (range' (c + 1) (i + 8) ++ [0]))
      (range' (d + 1) (i + 5)) = _
    congr 2
    show adjE (f7B i) (rotrL (i + 10) _) _ = _
    rw [rotrL_eq _ _ (by simp), show (hh :: d :: (range' (c + 1) (i + 8) ++ [0])).length - (i + 10) = 1 by
      simp, rotate_cons_succ, rotate_zero]
    rw [show d :: (range' (c + 1) (i + 8) ++ [0]) ++ [hh] = d :: (range' (c + 1) (i + 8) ++ [0, hh]) by simp]
    exact ih hh d (c + 1) (d + 1)

/-- The edges added by the first six steps. -/
def f7HeadE (j : ℕ) : List (ℕ × ℕ) :=
  [(1, 0), (1, j + 11), (1, 2), (2, j + 11), (2, j + 12), (2, 3), (j + 11, 0), (j + 11, j + 13),
   (j + 11, j + 12)]

/-- **The face-adjacency edges of F7**, hub degree `j + 8`. -/
def f7EM (j : ℕ) : List (ℕ × ℕ) := f7HeadE j ++ blkE (j + 13) (j + 12) 3 (j + 14) j

theorem adjE_f7M (j : ℕ) :
    adjE (f7Prog j) (range (j + 11)) (range' (j + 11) (j + 8)) = f7EM j := by
  have hr : range (j + 11) = 0 :: 1 :: 2 :: range' 3 (j + 8) := by
    rw [range_eq_range', show j + 11 = (j + 8) + 1 + 1 + 1 by omega, range'_succ, range'_succ, range'_succ]
  have hk : range' (j + 11) (j + 8) = (j + 11) :: (j + 12) :: (j + 13) :: range' (j + 14) (j + 5) := by
    rw [show j + 8 = (j + 5) + 1 + 1 + 1 by omega, range'_succ, range'_succ, range'_succ]
  have hB := adjE_f7BM j (j + 13) (j + 12) 3 (j + 14)
  have hd : (range' 3 (j + 8)).headD 0 = 3 := by
    rw [show j + 8 = (j + 7) + 1 by omega, range'_succ]; rfl
  rw [hr, hk, f7Prog, f7EM, f7HeadE]
  show (1, 0) :: (1, j + 11) :: (1, 2) :: adjE (.R (j + 10) :: .H :: .R 1 :: .H :: .R (j + 9) :: f7B j)
    (0 :: (j + 11) :: 2 :: range' 3 (j + 8)) ((j + 12) :: (j + 13) :: range' (j + 14) (j + 5)) = _
  -- R (j + 10): rotate left by one
  have s1 : rotrL (j + 10) (0 :: (j + 11) :: 2 :: range' 3 (j + 8)) =
      (j + 11) :: 2 :: (range' 3 (j + 8) ++ [0]) := by
    rw [rotrL_eq _ _ (by simp), show (0 :: (j + 11) :: 2 :: range' 3 (j + 8)).length - (j + 10) = 1 by simp,
      rotate_cons_succ, rotate_zero]; simp
  show _ :: _ :: _ :: adjE (.H :: .R 1 :: .H :: .R (j + 9) :: f7B j) (rotrL (j + 10) _) _ = _
  rw [s1]
  show _ :: _ :: _ :: (2, j + 11) :: (2, j + 12) :: (2, (range' 3 (j + 8) ++ [0]).headD (j + 11)) ::
    adjE (.R 1 :: .H :: .R (j + 9) :: f7B j) ((j + 11) :: (j + 12) :: (range' 3 (j + 8) ++ [0]))
      ((j + 13) :: range' (j + 14) (j + 5)) = _
  have hd' : (range' 3 (j + 8) ++ [0]).headD (j + 11) = 3 := by
    rw [show j + 8 = (j + 7) + 1 by omega, range'_succ]; rfl
  rw [hd']
  have s2 : rotrL 1 ((j + 11) :: (j + 12) :: (range' 3 (j + 8) ++ [0])) =
      0 :: (j + 11) :: (j + 12) :: range' 3 (j + 8) := by
    rw [show (j + 11) :: (j + 12) :: (range' 3 (j + 8) ++ [0]) =
      ((j + 11) :: (j + 12) :: range' 3 (j + 8)) ++ [0] by simp, rotrL_one_concat]
  show _ :: _ :: _ :: _ :: _ :: _ :: adjE (.H :: .R (j + 9) :: f7B j) (rotrL 1 _) _ = _
  rw [s2]
  show _ :: _ :: _ :: _ :: _ :: _ :: (j + 11, 0) :: (j + 11, j + 13) ::
    (j + 11, ((j + 12) :: range' 3 (j + 8)).headD 0) ::
    adjE (.R (j + 9) :: f7B j) (0 :: (j + 13) :: (j + 12) :: range' 3 (j + 8)) (range' (j + 14) (j + 5)) = _
  have s3 : rotrL (j + 9) (0 :: (j + 13) :: (j + 12) :: range' 3 (j + 8)) =
      (j + 12) :: (range' 3 (j + 8) ++ [0, j + 13]) := by
    rw [rotrL_eq _ _ (by simp), show (0 :: (j + 13) :: (j + 12) :: range' 3 (j + 8)).length - (j + 9) = 2 by
      simp, show 0 :: (j + 13) :: (j + 12) :: range' 3 (j + 8) =
        [0, j + 13] ++ ((j + 12) :: range' 3 (j + 8)) from rfl, rotR' (P := [0, j + 13]) (k := 2) rfl]; simp
  show _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: adjE (f7B j) (rotrL (j + 9) _) _ = _
  rw [s3, hB]
  rfl

end FourColor

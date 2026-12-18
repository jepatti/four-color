import FourColorGeometry.Fan.AdjEdges
import FourColorGeometry.Fan.FanRadius2

/-! # The face-adjacency edge list of the fan, for every n

Faces are named: ring `0 .. m+6`, kernel `k j = m + 7 + j` for `j < m + 5`
(`k 1` is the hub).  `adjE_fan` evaluates the edge fold of `fanProg (m + 6)` in closed form. -/

namespace FourColor

open _root_.List

theorem rotrL_eq (c : ℕ) (l : List ℕ) (h : c < l.length) : rotrL c l = l.rotate (l.length - c) := by
  simp [rotrL, Nat.mod_eq_of_lt h]

/-- The `Y` chain at the end of the program. -/
def ychainE (a : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | s, 0, z => [(s, a), (s, z), (a, z)]
  | s, i + 1, z => (s, a) :: (s, s + 1) :: ychainE a (s + 1) i z

theorem adjE_ychain (a z : ℕ) : ∀ i s, adjE (replicate (i + 1) CpStep.Y) (a :: (range' s (i + 1) ++ [z])) [] =
    ychainE a s i z := by
  intro i
  induction i with
  | zero => intro s; rfl
  | succ i ih =>
    intro s
    rw [replicate_succ, range'_succ]
    show (s, a) :: (s, s + 1) :: adjE (replicate (i + 1) CpStep.Y) (a :: (range' (s + 1) (i + 1) ++ [z])) [] = _
    rw [ih]; rfl

/-- Kernel face names. -/
abbrev kf (m j : ℕ) : ℕ := m + 7 + j

/-- Ring names before block `j` (of `m + 1`). -/
def ringB (m j : ℕ) : List ℕ := kf m (3 + j) :: (range' (3 + j) (m + 2 - j) ++ [kf m 2, kf m 1] ++ range' (kf m 3) j)

/-- The edges of blocks `j, .., j + i - 1`. -/
def blocksE (m : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | j, i + 1 => (3 + j, kf m (3 + j)) :: (3 + j, kf m (4 + j)) :: (3 + j, 4 + j) :: blocksE m (j + 1) i

theorem adjE_blocks (m : ℕ) (X : CProg) : ∀ i j, j + i = m + 1 →
    adjE (fanBlocks m i ++ X) (ringB m j) (range' (kf m (4 + j)) i) =
      blocksE m j i ++ adjE X (ringB m (m + 1)) [] := by
  intro i
  induction i with
  | zero => intro j hj; obtain rfl : j = m + 1 := by omega
            simp [fanBlocks, blocksE]
  | succ i ih =>
    intro j hj
    rw [fanBlocks_succ]
    have hr : ringB m j = kf m (3 + j) :: (3 + j) ::
        (range' (4 + j) (m + 1 - j) ++ [kf m 2, kf m 1] ++ range' (kf m 3) j) := by
      rw [ringB, show m + 2 - j = (m + 1 - j) + 1 by omega, range'_succ]
      simp [show 3 + j + 1 = 4 + j by omega]
    rw [hr, range'_succ]
    show (3 + j, kf m (3 + j)) :: (3 + j, kf m (4 + j)) ::
      (3 + j, (range' (4 + j) (m + 1 - j) ++ [kf m 2, kf m 1] ++ range' (kf m 3) j).headD (kf m (3 + j))) ::
      adjE (.R (m + 4) :: (fanBlocks m i ++ X))
        (kf m (3 + j) :: kf m (4 + j) :: (range' (4 + j) (m + 1 - j) ++ [kf m 2, kf m 1] ++ range' (kf m 3) j))
        (range' (kf m (4 + j) + 1) i) = _
    have hh : (range' (4 + j) (m + 1 - j) ++ [kf m 2, kf m 1] ++ range' (kf m 3) j).headD (kf m (3 + j))
        = 4 + j := by
      rw [show m + 1 - j = (m - j) + 1 by omega, range'_succ]; rfl
    rw [hh]
    show _ = _ :: _ :: _ :: (blocksE m (j + 1) i ++ _)
    congr 3
    show adjE (fanBlocks m i ++ X) (rotrL (m + 4) _) _ = _
    rw [rotrL_eq _ _ (by simp; omega), show (kf m (3 + j) :: kf m (4 + j) ::
      (range' (4 + j) (m + 1 - j) ++ [kf m 2, kf m 1] ++ range' (kf m 3) j)).length - (m + 4) = 1 by
        simp; omega, rotate_cons_succ, rotate_zero]
    have e1 : kf m (4 + j) + 1 = kf m (4 + (j + 1)) := by simp [kf]; omega
    have e2 : kf m (4 + j) :: (range' (4 + j) (m + 1 - j) ++ [kf m 2, kf m 1] ++ range' (kf m 3) j) ++
        [kf m (3 + j)] = ringB m (j + 1) := by
      rw [ringB, show 3 + (j + 1) = 4 + j by omega, show m + 2 - (j + 1) = m + 1 - j by omega,
        range'_concat]
      simp [kf]; omega
    rw [e1, e2, ih (j + 1) (by omega)]

theorem adjE_rest (m : ℕ) : adjE (fanRest m) (ringB m (m + 1)) [] =
    (m + 4, kf m (m + 4)) :: (m + 4, kf m 2) :: ychainE (kf m 1) (kf m 3) (m + 1) (kf m 2) := by
  have hr : ringB m (m + 1) = kf m (m + 4) :: (m + 4) :: kf m 2 :: kf m 1 :: range' (kf m 3) (m + 1) := by
    simp [ringB, show 3 + (m + 1) = m + 4 by omega, show m + 2 - (m + 1) = 1 by omega]
  rw [hr, fanRest]
  show _ :: _ :: adjE (.R (m + 2) :: replicate (m + 2) CpStep.Y)
    (kf m (m + 4) :: kf m 2 :: kf m 1 :: range' (kf m 3) (m + 1)) [] = _
  congr 2
  show adjE (replicate (m + 2) CpStep.Y) (rotrL (m + 2) _) [] = _
  rw [rotrL_eq _ _ (by simp), show (kf m (m + 4) :: kf m 2 :: kf m 1 :: range' (kf m 3) (m + 1)).length
    - (m + 2) = 2 by simp,
    show kf m (m + 4) :: kf m 2 :: kf m 1 :: range' (kf m 3) (m + 1) =
      [kf m (m + 4), kf m 2] ++ (kf m 1 :: range' (kf m 3) (m + 1)) from rfl, rotR' (by simp)]
  have e : kf m 1 :: range' (kf m 3) (m + 1) ++ [kf m (m + 4)] ++ [kf m 2] =
      kf m 1 :: (range' (kf m 3) (m + 1 + 1) ++ [kf m 2]) := by
    have h : range' (kf m 3) (m + 1 + 1) = range' (kf m 3) (m + 1) ++ [kf m (m + 4)] := by
      rw [range'_concat (s := kf m 3) (n := m + 1)]; simp [kf]; omega
    rw [h]; simp
  rw [show [kf m (m + 4), kf m 2] = [kf m (m + 4)] ++ [kf m 2] from rfl, ← append_assoc, e,
    show m + 2 = (m + 1) + 1 by omega, adjE_ychain]

/-- The edges added by the first twelve steps. -/
def headE (m : ℕ) : List (ℕ × ℕ) :=
  [(1, 0), (1, kf m 0), (1, 2), (0, m + 6), (0, kf m 1), (0, kf m 0),
   (m + 5, m + 4), (m + 5, kf m 2), (m + 5, m + 6), (m + 6, kf m 2), (m + 6, kf m 1),
   (2, kf m 0), (2, kf m 3), (2, 3), (kf m 0, kf m 1), (kf m 0, kf m 3)]

/-- **The face-adjacency edges of the fan**, every hub size `n = m + 6`. -/
def fanE (m : ℕ) : List (ℕ × ℕ) :=
  headE m ++ blocksE m 0 (m + 1) ++
    ((m + 4, kf m (m + 4)) :: (m + 4, kf m 2) :: ychainE (kf m 1) (kf m 3) (m + 1) (kf m 2))

theorem adjE_fan (m : ℕ) :
    adjE (fanProg (m + 6)) (range (m + 7)) (range' (m + 7) (m + 5)) = fanE m := by
  rw [fanProg_eq]
  generalize hQ : fanBlocks m (m + 1) ++ fanRest m = Q
  have hT : adjE Q (ringB m 0) (range' (kf m 4) (m + 1)) = blocksE m 0 (m + 1) ++
      ((m + 4, kf m (m + 4)) :: (m + 4, kf m 2) :: ychainE (kf m 1) (kf m 3) (m + 1) (kf m 2)) := by
    rw [← hQ, adjE_blocks m _ (m + 1) 0 (by omega), adjE_rest]
  have s12 : adjE (.R (m + 4) :: Q) (kf m 1 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2]))
      (range' (kf m 4) (m + 1)) = blocksE m 0 (m + 1) ++
      ((m + 4, kf m (m + 4)) :: (m + 4, kf m 2) :: ychainE (kf m 1) (kf m 3) (m + 1) (kf m 2)) := by
    show adjE Q (rotrL (m + 4) _) _ = _
    rw [rotrL_eq _ _ (by simp), show (kf m 1 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2])).length -
      (m + 4) = 1 by simp, rotate_cons_succ, rotate_zero, ← hT]
    simp [ringB]
  have s10 : adjE (.R 1 :: .Y :: .R (m + 4) :: Q) (kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2, kf m 1]))
      (range' (kf m 4) (m + 1)) = (kf m 0, kf m 1) :: (kf m 0, kf m 3) :: blocksE m 0 (m + 1) ++
      ((m + 4, kf m (m + 4)) :: (m + 4, kf m 2) :: ychainE (kf m 1) (kf m 3) (m + 1) (kf m 2)) := by
    show adjE (.Y :: .R (m + 4) :: Q) (rotrL 1 _) _ = _
    rw [rotrL_eq _ _ (by simp), show (kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2, kf m 1])).length -
      1 = (kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2])).length by simp,
      show kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2, kf m 1]) =
        (kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2])) ++ [kf m 1] by simp, rotR' rfl]
    show (kf m 0, kf m 1) :: (kf m 0, kf m 3) :: adjE (.R (m + 4) :: Q)
      (kf m 1 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2])) _ = _
    rw [s12]; rfl
  generalize hT' : (kf m 0, kf m 1) :: (kf m 0, kf m 3) :: blocksE m 0 (m + 1) ++
      ((m + 4, kf m (m + 4)) :: (m + 4, kf m 2) :: ychainE (kf m 1) (kf m 3) (m + 1) (kf m 2)) = T at s10
  have s8 : adjE (.R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      (kf m 2 :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 2)) (kf m 3 :: range' (kf m 4) (m + 1)) =
      (2, kf m 0) :: (2, kf m 3) :: (2, 3) :: T := by
    show adjE (.H :: .R 1 :: .Y :: .R (m + 4) :: Q) (rotrL (m + 4) _) _ = _
    rw [rotrL_eq _ _ (by simp), show (kf m 2 :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 2)).length -
      (m + 4) = 2 by simp, show kf m 2 :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 2) =
        [kf m 2, kf m 1] ++ (kf m 0 :: 2 :: range' 3 (m + 2)) from rfl, rotR' (by simp)]
    show (2, kf m 0) :: (2, kf m 3) :: (2, 3) :: adjE (.R 1 :: .Y :: .R (m + 4) :: Q)
      (kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2, kf m 1])) (range' (kf m 4) (m + 1)) = _
    rw [s10]
  have s6 : adjE (.R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      ((m + 4) :: kf m 2 :: (m + 6) :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 1))
      (kf m 3 :: range' (kf m 4) (m + 1)) =
      (m + 6, kf m 2) :: (m + 6, kf m 1) :: (2, kf m 0) :: (2, kf m 3) :: (2, 3) :: T := by
    show adjE (.Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) (rotrL (m + 6) _) _ = _
    rw [rotrL_eq _ _ (by simp), show ((m + 4) :: kf m 2 :: (m + 6) :: kf m 1 :: kf m 0 :: 2 ::
      range' 3 (m + 1)).length - (m + 6) = 1 by simp, rotate_cons_succ, rotate_zero]
    have e : range' 3 (m + 1) ++ [m + 4] = range' 3 (m + 2) := by
      rw [range'_concat (s := 3) (n := m + 1)]; simp; omega
    simp only [cons_append, e]
    show (m + 6, kf m 2) :: (m + 6, kf m 1) :: adjE (.R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      (kf m 2 :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 2)) (kf m 3 :: range' (kf m 4) (m + 1)) = _
    rw [s8]
  have s4 : adjE (.R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      ((m + 6) :: kf m 1 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5]))
      (kf m 2 :: kf m 3 :: range' (kf m 4) (m + 1)) =
      (m + 5, m + 4) :: (m + 5, kf m 2) :: (m + 5, m + 6) ::
        (m + 6, kf m 2) :: (m + 6, kf m 1) :: (2, kf m 0) :: (2, kf m 3) :: (2, 3) :: T := by
    show adjE (.H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      (rotrL 2 _) _ = _
    have e : (m + 6) :: kf m 1 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5]) =
        ((m + 6) :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 1)) ++ [m + 4, m + 5] := by
      rw [range'_concat (s := 3) (n := m + 1)]; simp; omega
    rw [rotrL_eq _ _ (by simp), e, show (((m + 6) :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 1)) ++
      [m + 4, m + 5]).length - 2 = ((m + 6) :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 1)).length by simp,
      rotR' rfl]
    show (m + 5, m + 4) :: (m + 5, kf m 2) :: (m + 5, m + 6) :: adjE (.R (m + 6) :: .Y :: .R (m + 4) ::
      .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      ((m + 4) :: kf m 2 :: (m + 6) :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 1))
      (kf m 3 :: range' (kf m 4) (m + 1)) = _
    rw [s6]
  have s2 : adjE (.R 1 :: .H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y ::
      .R (m + 4) :: Q) (0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5, m + 6]))
      (kf m 1 :: kf m 2 :: kf m 3 :: range' (kf m 4) (m + 1)) =
      (0, m + 6) :: (0, kf m 1) :: (0, kf m 0) :: (m + 5, m + 4) :: (m + 5, kf m 2) :: (m + 5, m + 6) ::
        (m + 6, kf m 2) :: (m + 6, kf m 1) :: (2, kf m 0) :: (2, kf m 3) :: (2, 3) :: T := by
    show adjE (.H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      (rotrL 1 _) _ = _
    rw [rotrL_eq _ _ (by simp), show (0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5, m + 6])) =
      (0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5])) ++ [m + 6] by simp,
      show ((0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5])) ++ [m + 6]).length - 1 =
        (0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5])).length by simp, rotR' rfl]
    show (0, m + 6) :: (0, kf m 1) :: (0, kf m 0) :: adjE (.R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) ::
      .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      ((m + 6) :: kf m 1 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5]))
      (kf m 2 :: kf m 3 :: range' (kf m 4) (m + 1)) = _
    rw [s4]
  have hr : range (m + 7) = 0 :: 1 :: 2 :: (range' 3 (m + 2) ++ [m + 5, m + 6]) := by
    rw [show m + 7 = m + 5 + 1 + 1 by omega, range_succ, range_succ, range_eq_range',
      show m + 5 = m + 2 + 1 + 1 + 1 by omega, range'_succ, range'_succ, range'_succ]
    simp
  have hk : range' (m + 7) (m + 5) = kf m 0 :: kf m 1 :: kf m 2 :: kf m 3 :: range' (kf m 4) (m + 1) := by
    simp [range'_succ, kf]
  rw [hr, hk]
  show (1, 0) :: (1, kf m 0) :: (1, 2) :: adjE (.R 1 :: .H :: .R 2 :: .H :: .R (m + 6) :: .Y ::
    .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) (0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5, m + 6]))
      (kf m 1 :: kf m 2 :: kf m 3 :: range' (kf m 4) (m + 1)) = _
  rw [s2, ← hT', fanE, headE]
  rfl

end FourColor

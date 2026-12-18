import FourColorGeometry.Fan.CtrEdges
import FourColorGeometry.Fan.FanEdges

/-! # The kernel edges of the fan, for every n

`ctrE_fan` evaluates the kernel-edge list of `fanProg (m + 6)` (in the port's `ctrenum`
order) in closed form, with the face names of `FanEdges`. -/

namespace FourColor

open _root_.List

theorem ctrE_ychain (a z : ℕ) : ∀ i s, ctrE (replicate (i + 1) CpStep.Y) (a :: (range' s (i + 1) ++ [z])) [] =
    (range' (s + 1) i).map fun x => (a, x) := by
  intro i
  induction i with
  | zero => intro s; rfl
  | succ i ih =>
    intro s
    have e : a :: (range' s (i + 1 + 1) ++ [z]) = a :: s :: (range' (s + 1) (i + 1) ++ [z]) := by
      rw [range'_succ]; rfl
    rw [e, replicate_succ, show replicate (i + 1) CpStep.Y = CpStep.Y :: replicate i CpStep.Y from rfl]
    show (a, (range' (s + 1) (i + 1) ++ [z]).headD a) ::
      ctrE (CpStep.Y :: replicate i CpStep.Y) (a :: ((range' (s + 1) (i + 1) ++ [z]).headD a ::
        (range' (s + 1) (i + 1) ++ [z]).tail)) [] = _
    rw [range'_succ]
    simp only [cons_append, headD_cons, tail_cons]
    rw [← cons_append, ← range'_succ, ← replicate_succ, ih (s + 1)]
    simp [range'_succ]

/-- The kernel edges of blocks `j, .., j + i - 1`. -/
def cblocksE (m : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | j, i + 1 => (3 + j, kf m (4 + j)) :: (kf m (3 + j), kf m (4 + j)) :: (4 + j, kf m (4 + j)) ::
      cblocksE m (j + 1) i

theorem length_cblocksE (m : ℕ) : ∀ i j, (cblocksE m j i).length = 3 * i := by
  intro i; induction i with
  | zero => intro j; rfl
  | succ i ih => intro j; simp [cblocksE, ih]; omega

theorem ctrE_blocks (m : ℕ) (X : CProg) : ∀ i j, j + i = m + 1 →
    ctrE (fanBlocks m i ++ X) (ringB m j) (range' (kf m (4 + j)) i) =
      cblocksE m j i ++ ctrE X (ringB m (m + 1)) [] := by
  intro i
  induction i with
  | zero => intro j hj; obtain rfl : j = m + 1 := by omega
            simp [fanBlocks, cblocksE]
  | succ i ih =>
    intro j hj
    rw [fanBlocks_succ]
    have hr : ringB m j = kf m (3 + j) :: (3 + j) ::
        (range' (4 + j) (m + 1 - j) ++ [kf m 2, kf m 1] ++ range' (kf m 3) j) := by
      rw [ringB, show m + 2 - j = (m + 1 - j) + 1 by omega, range'_succ]
      simp [show 3 + j + 1 = 4 + j by omega]
    rw [hr, range'_succ]
    show (3 + j, kf m (4 + j)) :: (kf m (3 + j), kf m (4 + j)) ::
      ((range' (4 + j) (m + 1 - j) ++ [kf m 2, kf m 1] ++ range' (kf m 3) j).headD (kf m (3 + j)),
        kf m (4 + j)) ::
      ctrE (.R (m + 4) :: (fanBlocks m i ++ X))
        (kf m (3 + j) :: kf m (4 + j) :: (range' (4 + j) (m + 1 - j) ++ [kf m 2, kf m 1] ++ range' (kf m 3) j))
        (range' (kf m (4 + j) + 1) i) = _
    have hh : (range' (4 + j) (m + 1 - j) ++ [kf m 2, kf m 1] ++ range' (kf m 3) j).headD (kf m (3 + j))
        = 4 + j := by
      rw [show m + 1 - j = (m - j) + 1 by omega, range'_succ]; rfl
    rw [hh]
    show _ = _ :: _ :: _ :: (cblocksE m (j + 1) i ++ _)
    congr 3
    show ctrE (fanBlocks m i ++ X) (rotrL (m + 4) _) _ = _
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

theorem ctrE_rest (m : ℕ) : ctrE (fanRest m) (ringB m (m + 1)) [] =
    (kf m (m + 4), kf m 2) :: (range' (kf m 4) (m + 1)).map fun x => (kf m 1, x) := by
  have hr : ringB m (m + 1) = kf m (m + 4) :: (m + 4) :: kf m 2 :: kf m 1 :: range' (kf m 3) (m + 1) := by
    simp [ringB, show 3 + (m + 1) = m + 4 by omega, show m + 2 - (m + 1) = 1 by omega]
  rw [hr, fanRest]
  show _ :: ctrE (.R (m + 2) :: replicate (m + 2) CpStep.Y)
    (kf m (m + 4) :: kf m 2 :: kf m 1 :: range' (kf m 3) (m + 1)) [] = _
  congr 1
  show ctrE (replicate (m + 2) CpStep.Y) (rotrL (m + 2) _) [] = _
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
    show m + 2 = (m + 1) + 1 by omega, ctrE_ychain]

/-- The kernel edges added by the first twelve steps. -/
def cheadE (m : ℕ) : List (ℕ × ℕ) :=
  [(1, kf m 0), (0, kf m 0), (2, kf m 0), (0, kf m 1), (m + 6, kf m 1), (kf m 0, kf m 1),
   (m + 5, kf m 2), (m + 4, kf m 2), (m + 6, kf m 2), (kf m 2, kf m 1),
   (2, kf m 3), (kf m 0, kf m 3), (3, kf m 3), (kf m 1, kf m 3)]

/-- The tail edges. -/
def ctailE (m : ℕ) : List (ℕ × ℕ) :=
  (kf m (m + 4), kf m 2) :: (range' (kf m 4) (m + 1)).map fun x => (kf m 1, x)

/-- **The kernel edges of the fan** in `ctrenum` order, every hub size `n = m + 6`. -/
def ctrFanE (m : ℕ) : List (ℕ × ℕ) := cheadE m ++ cblocksE m 0 (m + 1) ++ ctailE m

theorem ctrE_fan (m : ℕ) :
    ctrE (fanProg (m + 6)) (range (m + 7)) (range' (m + 7) (m + 5)) = ctrFanE m := by
  rw [fanProg_eq]
  generalize hQ : fanBlocks m (m + 1) ++ fanRest m = Q
  have hT : ctrE Q (ringB m 0) (range' (kf m 4) (m + 1)) = cblocksE m 0 (m + 1) ++ ctailE m := by
    rw [← hQ, ctrE_blocks m _ (m + 1) 0 (by omega), ctrE_rest, ctailE]
  have s12 : ctrE (.R (m + 4) :: Q) (kf m 1 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2]))
      (range' (kf m 4) (m + 1)) = cblocksE m 0 (m + 1) ++ ctailE m := by
    show ctrE Q (rotrL (m + 4) _) _ = _
    rw [rotrL_eq _ _ (by simp), show (kf m 1 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2])).length -
      (m + 4) = 1 by simp, rotate_cons_succ, rotate_zero, ← hT]
    simp [ringB]
  have s10 : ctrE (.R 1 :: .Y :: .R (m + 4) :: Q) (kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2, kf m 1]))
      (range' (kf m 4) (m + 1)) = (kf m 1, kf m 3) :: (cblocksE m 0 (m + 1) ++ ctailE m) := by
    show ctrE (.Y :: .R (m + 4) :: Q) (rotrL 1 _) _ = _
    rw [rotrL_eq _ _ (by simp), show (kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2, kf m 1])).length -
      1 = (kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2])).length by simp,
      show kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2, kf m 1]) =
        (kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2])) ++ [kf m 1] by simp, rotR' rfl]
    show (kf m 1, kf m 3) :: ctrE (.R (m + 4) :: Q)
      (kf m 1 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2])) _ = _
    rw [s12]
  generalize hT' : (kf m 1, kf m 3) :: (cblocksE m 0 (m + 1) ++ ctailE m) = T at s10
  have s8 : ctrE (.R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      (kf m 2 :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 2)) (kf m 3 :: range' (kf m 4) (m + 1)) =
      (2, kf m 3) :: (kf m 0, kf m 3) :: (3, kf m 3) :: T := by
    show ctrE (.H :: .R 1 :: .Y :: .R (m + 4) :: Q) (rotrL (m + 4) _) _ = _
    rw [rotrL_eq _ _ (by simp), show (kf m 2 :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 2)).length -
      (m + 4) = 2 by simp, show kf m 2 :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 2) =
        [kf m 2, kf m 1] ++ (kf m 0 :: 2 :: range' 3 (m + 2)) from rfl, rotR' (by simp)]
    show (2, kf m 3) :: (kf m 0, kf m 3) :: (3, kf m 3) :: ctrE (.R 1 :: .Y :: .R (m + 4) :: Q)
      (kf m 0 :: kf m 3 :: (range' 3 (m + 2) ++ [kf m 2, kf m 1])) (range' (kf m 4) (m + 1)) = _
    rw [s10]
  have s6 : ctrE (.R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      ((m + 4) :: kf m 2 :: (m + 6) :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 1))
      (kf m 3 :: range' (kf m 4) (m + 1)) =
      (kf m 2, kf m 1) :: (2, kf m 3) :: (kf m 0, kf m 3) :: (3, kf m 3) :: T := by
    show ctrE (.Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) (rotrL (m + 6) _) _ = _
    rw [rotrL_eq _ _ (by simp), show ((m + 4) :: kf m 2 :: (m + 6) :: kf m 1 :: kf m 0 :: 2 ::
      range' 3 (m + 1)).length - (m + 6) = 1 by simp, rotate_cons_succ, rotate_zero]
    have e : range' 3 (m + 1) ++ [m + 4] = range' 3 (m + 2) := by
      rw [range'_concat (s := 3) (n := m + 1)]; simp; omega
    simp only [cons_append, e]
    show (kf m 2, kf m 1) :: ctrE (.R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      (kf m 2 :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 2)) (kf m 3 :: range' (kf m 4) (m + 1)) = _
    rw [s8]
  have s4 : ctrE (.R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      ((m + 6) :: kf m 1 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5]))
      (kf m 2 :: kf m 3 :: range' (kf m 4) (m + 1)) =
      (m + 5, kf m 2) :: (m + 4, kf m 2) :: (m + 6, kf m 2) ::
        (kf m 2, kf m 1) :: (2, kf m 3) :: (kf m 0, kf m 3) :: (3, kf m 3) :: T := by
    show ctrE (.H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      (rotrL 2 _) _ = _
    have e : (m + 6) :: kf m 1 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5]) =
        ((m + 6) :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 1)) ++ [m + 4, m + 5] := by
      rw [range'_concat (s := 3) (n := m + 1)]; simp; omega
    rw [rotrL_eq _ _ (by simp), e, show (((m + 6) :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 1)) ++
      [m + 4, m + 5]).length - 2 = ((m + 6) :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 1)).length by simp,
      rotR' rfl]
    show (m + 5, kf m 2) :: (m + 4, kf m 2) :: (m + 6, kf m 2) :: ctrE (.R (m + 6) :: .Y :: .R (m + 4) ::
      .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      ((m + 4) :: kf m 2 :: (m + 6) :: kf m 1 :: kf m 0 :: 2 :: range' 3 (m + 1))
      (kf m 3 :: range' (kf m 4) (m + 1)) = _
    rw [s6]
  have s2 : ctrE (.R 1 :: .H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y ::
      .R (m + 4) :: Q) (0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5, m + 6]))
      (kf m 1 :: kf m 2 :: kf m 3 :: range' (kf m 4) (m + 1)) =
      (0, kf m 1) :: (m + 6, kf m 1) :: (kf m 0, kf m 1) :: (m + 5, kf m 2) :: (m + 4, kf m 2) ::
        (m + 6, kf m 2) :: (kf m 2, kf m 1) :: (2, kf m 3) :: (kf m 0, kf m 3) :: (3, kf m 3) :: T := by
    show ctrE (.H :: .R 2 :: .H :: .R (m + 6) :: .Y :: .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
      (rotrL 1 _) _ = _
    rw [rotrL_eq _ _ (by simp), show (0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5, m + 6])) =
      (0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5])) ++ [m + 6] by simp,
      show ((0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5])) ++ [m + 6]).length - 1 =
        (0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5])).length by simp, rotR' rfl]
    show (0, kf m 1) :: (m + 6, kf m 1) :: (kf m 0, kf m 1) :: ctrE (.R 2 :: .H :: .R (m + 6) :: .Y ::
      .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q)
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
  show (1, kf m 0) :: (0, kf m 0) :: (2, kf m 0) :: ctrE (.R 1 :: .H :: .R 2 :: .H :: .R (m + 6) :: .Y ::
    .R (m + 4) :: .H :: .R 1 :: .Y :: .R (m + 4) :: Q) (0 :: kf m 0 :: 2 :: (range' 3 (m + 2) ++ [m + 5, m + 6]))
      (kf m 1 :: kf m 2 :: kf m 3 :: range' (kf m 4) (m + 1)) = _
  rw [s2, ← hT', ctrFanE, cheadE]
  rfl

end FourColor

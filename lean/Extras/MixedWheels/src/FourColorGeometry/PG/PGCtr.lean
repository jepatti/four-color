import FourColorGeometry.PG.PGProg
import FourColorGeometry.MW.MWCtr

/-! # Pentagon wheel with one gap: the kernel edge list `ctrE` (the port's contract-edge order) -/

namespace FourColor
namespace PG

open _root_.List MW

def cychz (hub R : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 => (hub, R + i) :: cychz hub R i

def pCTail (R j : ℕ) : List (ℕ × ℕ) :=
  [(2, R + j + 1), (R + j + 1, R + j + 2), (2, R + j + 2), (R + j, R + j + 2)] ++ cychz (R + j + 2) R j

/-- **The kernel edges of the gap configuration, in `ctrE` order** (`R = j + 4`). -/
def pgC (j : ℕ) : List (ℕ × ℕ) :=
  let R := j + 4
  [(1, R), (0, R), (2, R), (0, R + 1), (R - 1, R + 1), (R, R + 1)] ++ cMid R (R - 1) 1 (replicate j false) ++
    pCTail R j

theorem ctrE_ychz (hub R : ℕ) : ∀ i,
    ctrE (replicate (i + 1) CpStep.Y) (hub :: (wr R i ++ [2])) [] = cychz hub R i
  | 0 => by simp [wr, cychz, ctrE]
  | i + 1 => by
    rw [replicate_succ, wr_succ]
    have hw : wr R i = (R + i) :: (range' R i).reverse := by simp [wr, range'_concat]
    rw [hw, show replicate (i + 1) CpStep.Y = CpStep.Y :: replicate i CpStep.Y from rfl]
    show (hub, R + i) :: ctrE (CpStep.Y :: replicate i CpStep.Y) (hub :: ((R + i) ::
      (range' R i).reverse ++ [2])) [] = _
    rw [← replicate_succ, ← hw, ctrE_ychz hub R i]; rfl

theorem ctrE_Rn (n : ℕ) (cp : CProg) (r k : List ℕ) : ctrE (.R n :: cp) r k = ctrE cp (rotrL n r) k := by
  cases cp <;> rfl

theorem ctrE_tail (R j : ℕ) :
    ctrE (.R 1 :: .Y :: hubTail (j + 1)) (3 :: (wr R (j + 1) ++ [2])) [R + j + 2] = pCTail R j := by
  have hrot : rotrL (j + 2) (2 :: (R + j + 2) :: wr R j) = (R + j + 2) :: (wr R j ++ [2]) := by
    rw [rotrL]
    simp only [length_cons, wr, length_reverse, length_range']
    rw [Nat.mod_eq_of_lt (by omega), show j + 1 + 1 + 1 - (j + 2) = 1 by omega]
    simp
  have hw : wr R j = (R + j) :: (range' R j).reverse := by simp [wr, range'_concat]
  rw [show 3 :: (wr R (j + 1) ++ [2]) = (3 :: wr R (j + 1)) ++ [2] by simp, ctrE_R1 _ _ _ _ (by simp),
    wr_succ, hubTail, cons_append, ctrE_Y, hw]
  rw [show R + j + 1 + 1 = R + j + 2 by omega, ctrE_H, ← hw, singleton_append, ctrE_Rn,
    show j + 1 + 1 = j + 2 by omega, hrot, ctrE_ychz]
  simp only [pCTail, hw, headD_cons, cons_append, nil_append]

/-- **The kernel edge list of the gap program, in closed form.** -/
theorem ctrE_pg (j : ℕ) :
    ctrE (pgProg j) (range (j + 4)) (range' (j + 4) (j + 3)) = pgC j := by
  set R := j + 4 with hR
  have er : range R = 0 :: 1 :: 2 :: (range' 3 (R - 3)) := by
    rw [range_eq_range', show R = 3 + (R - 3) by omega, ← range'_append]; simp [range']
  have ek : range' R (j + 3) = R :: (R + 1) :: (range' (R + 1 + 1) j ++ [R + j + 2]) := by
    rw [show j + 3 = (j + 1) + 1 + 1 by omega, range'_succ, range'_succ, range'_1_concat,
      show R + 1 + 1 + j = R + j + 2 by omega]
  rw [er, ek]
  simp only [pgProg, cons_append, nil_append]
  rw [ctrE_H]
  have e2 : (range' 3 (R - 3)) = range' 3 (R - 4) ++ [R - 1] := by
    rw [show R - 3 = (R - 4) + 1 by omega, range'_1_concat]; congr 2; omega
  rw [e2, show 0 :: R :: 2 :: (range' 3 (R - 4) ++ [R - 1]) = (0 :: R :: 2 :: range' 3 (R - 4)) ++ [R - 1] by simp,
    ctrE_R1 _ _ _ _ (by simp), ctrE_H]
  have ering : (R - 1) :: (R + 1) :: R :: 2 :: range' 3 (R - 4) =
      (R - 1) :: (wr R 1 ++ range' 2 ((R - 1) - 2)) := by
    rw [show (R - 1) - 2 = (R - 4) + 1 by omega, range'_succ]; simp [wr, range']
  rw [ering]
  have hq : R - 1 = rq (replicate j false) true := by simp [rq, pk]; omega
  rw [show range' (R + 1 + 1) j = range' (R + 1 + 1) (replicate j false).length by simp]
  rw [ctrE_mid R true _ [R + j + 2] (replicate j false) (R - 1) 1 hq]
  simp only [length_replicate]
  rw [show rq [] true = 3 from rfl, show (3 : ℕ) - 2 = 1 from rfl, range'_one,
    show 1 + j = j + 1 by omega, ctrE_tail]
  simp only [pgC, ← hR, cons_append, nil_append, append_assoc]

end PG
end FourColor

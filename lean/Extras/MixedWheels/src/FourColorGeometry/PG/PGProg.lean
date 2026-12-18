import FourColorGeometry.MW.MWProg

/-! # Pentagon wheel with one gap: the construction program and its face adjacency

`K_j`: a hub of degree `j + 3` whose neighbors are `p = j + 2` consecutive pentagons `w_0 … w_{p-1}`
and one more face `z` that is *not* in the configuration (a ring face).  A hub surrounded only by
pentagons cannot be written as a configuration program (every rim corner touches two pentagons, so
no first face can be peeled); `K_j` can, and it sits inside the all-pentagon wheel.

Ring names `0 … R-1` (`R = j + 4`): `z = 2`, corner `r_0 = 1` (between `z` and `w_0`), `r_1 = 0`,
`r_i = R + 1 - i` for `2 ≤ i ≤ p` (so `r_p = 3`, between `w_{p-1}` and `z`).  Wheel faces `R + i`,
hub `R + p`.  The program is the mixed-wheel program for all-pentagon `mid` with one more hub step. -/

namespace FourColor
namespace PG

open _root_.List MW

/-- **The gap program**: `p = j + 2` pentagons and a ring face `z` round a hub of degree `j + 3`. -/
def pgProg (j : ℕ) : CProg :=
  [.H, .R 1, .H] ++ ((replicate j false).flatMap blkMid ++ ([.R 1, .Y] ++ hubTail (j + 1)))

theorem cprsize_pg (j : ℕ) : cprsize (pgProg j) = j + 4 := by
  have h := cprsize_mid ([.R 1, .Y] ++ hubTail (j + 1)) (replicate j false)
  have h2 : cprsize ([CpStep.R 1, .Y] ++ hubTail (j + 1)) = j + 4 := by
    simp only [cons_append, nil_append, cprsize]; rw [cprsize_hubTail]
  rw [h2] at h
  simp only [length_replicate, map_replicate, sum_replicate, pk, smul_eq_mul, mul_one] at h
  simp only [pgProg, cons_append, nil_append, cprsize]; simp at h; omega

theorem cpksize_pg (j : ℕ) : cpksize (pgProg j) = j + 3 := by
  simp only [pgProg, cons_append, nil_append, cpksize]
  rw [cpksize_mid]
  simp only [cpksize, cons_append, nil_append, length_replicate]
  rw [cpksize_hubTail]

theorem RYH_pg (j : ℕ) : RYH (pgProg j) := by
  intro s hs
  simp only [pgProg, hubTail, mem_append, mem_cons, mem_flatMap, mem_replicate, not_mem_nil, or_false] at hs
  rcases hs with (rfl | rfl | rfl) | ⟨b, ⟨-, rfl⟩, hb⟩ | (rfl | rfl) | (rfl | rfl) | ⟨-, rfl⟩
  all_goals first | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inl rfl) | exact Or.inl ⟨_, rfl⟩ | skip
  simp [blkMid] at hb; rcases hb with rfl | rfl <;> simp

theorem pg_isConfig (j : ℕ) : ConfigProg (pgProg j) := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rcases RYH_pg j s hs with ⟨n, rfl⟩ | rfl | rfl <;> trivial
  · have : pgProg j = ([.H, .R 1, .H] ++ ((replicate j false).flatMap blkMid ++
        [.R 1, .Y, .H, .R (j + 2)] ++ replicate j .Y)) ++ [.Y] := by
      simp [pgProg, hubTail, replicate_succ']
    rw [this, getLast?_concat]

/-! ### The edge fold in closed form -/

/-- the closing chain: hub `hub`, wheel names `R + i … R`, then `z = 2` -/
def ychz (hub R : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(R, hub), (R, 2), (hub, 2)]
  | i + 1 => (R + i + 1, hub) :: (R + i + 1, R + i) :: ychz hub R i

def pTail (R j : ℕ) : List (ℕ × ℕ) :=
  [(3, 2), (3, R + j + 1), (R + j + 1, 2), (R + j + 1, R + j + 2), (R + j + 1, R + j)] ++ ychz (R + j + 2) R j

/-- **The face-adjacency edges of the gap configuration** (`R = j + 4`). -/
def pgE (j : ℕ) : List (ℕ × ℕ) :=
  let R := j + 4
  [(1, 0), (1, R), (1, 2), (0, R - 1), (0, R + 1), (0, R)] ++ eMid R (R - 1) 1 (replicate j false) ++
    pTail R j

theorem adjE_ychz (hub R : ℕ) : ∀ i,
    adjE (replicate (i + 1) CpStep.Y) (hub :: (wr R i ++ [2])) [] = ychz hub R i
  | 0 => by simp [wr, ychz, adjE]
  | i + 1 => by
    rw [replicate_succ, wr_succ]
    have hw : wr R i = (R + i) :: (range' R i).reverse := by simp [wr, range'_concat]
    rw [hw]
    show (R + i + 1, hub) :: (R + i + 1, R + i) :: adjE (replicate (i + 1) CpStep.Y) (hub :: ((R + i) ::
      (range' R i).reverse ++ [2])) [] = _
    rw [← hw, adjE_ychz hub R i]; rfl

theorem adjE_tail (R j : ℕ) :
    adjE ([.R 1, .Y] ++ hubTail (j + 1)) (3 :: (wr R (j + 1) ++ [2])) [R + j + 2] = pTail R j := by
  have hrot : rotrL (j + 2) (2 :: (R + j + 2) :: wr R j) = (R + j + 2) :: (wr R j ++ [2]) := by
    rw [rotrL]
    simp only [length_cons, wr, length_reverse, length_range']
    rw [Nat.mod_eq_of_lt (by omega), show j + 1 + 1 + 1 - (j + 2) = 1 by omega]
    simp
  rw [show 3 :: (wr R (j + 1) ++ [2]) = (3 :: wr R (j + 1)) ++ [2] by simp, cons_append, cons_append,
    nil_append, adjE_R1 _ _ _ _ (by simp), wr_succ, adjE_Y]
  simp only [hubTail, cons_append, nil_append]
  rw [show wr R j = (R + j) :: (range' R j).reverse by simp [wr, range'_concat]]
  rw [show R + j + 1 + 1 = R + j + 2 by omega, adjE_H, ← show wr R j = (R + j) :: (range' R j).reverse by
    simp [wr, range'_concat], adjE, hrot, adjE_ychz]
  rfl

/-- **The edge fold of the gap program, in closed form.** -/
theorem adjE_pg (j : ℕ) :
    adjE (pgProg j) (range (j + 4)) (range' (j + 4) (j + 3)) = pgE j := by
  set R := j + 4 with hR
  have er : range R = 0 :: 1 :: 2 :: (range' 3 (R - 3)) := by
    rw [range_eq_range', show R = 3 + (R - 3) by omega, ← range'_append]; simp [range']
  have ek : range' R (j + 3) = R :: (R + 1) :: (range' (R + 1 + 1) j ++ [R + j + 2]) := by
    rw [show j + 3 = (j + 1) + 1 + 1 by omega, range'_succ, range'_succ, range'_1_concat,
      show R + 1 + 1 + j = R + j + 2 by omega]
  rw [er, ek]
  simp only [pgProg, cons_append, nil_append]
  rw [adjE_H]
  have e2 : (range' 3 (R - 3)) = range' 3 (R - 4) ++ [R - 1] := by
    rw [show R - 3 = (R - 4) + 1 by omega, range'_1_concat]; congr 2; omega
  rw [e2, show 0 :: R :: 2 :: (range' 3 (R - 4) ++ [R - 1]) = (0 :: R :: 2 :: range' 3 (R - 4)) ++ [R - 1] by simp,
    adjE_R1 _ _ _ _ (by simp), adjE_H]
  have ering : (R - 1) :: (R + 1) :: R :: 2 :: range' 3 (R - 4) =
      (R - 1) :: (wr R 1 ++ range' 2 ((R - 1) - 2)) := by
    rw [show (R - 1) - 2 = (R - 4) + 1 by omega, range'_succ]; simp [wr, range']
  rw [ering]
  have hq : R - 1 = rq (replicate j false) true := by simp [rq, pk]; omega
  rw [show range' (R + 1 + 1) j = range' (R + 1 + 1) (replicate j false).length by simp]
  rw [adjE_mid R true _ [R + j + 2] (replicate j false) (R - 1) 1 hq]
  simp only [length_replicate]
  rw [show rq [] true = 3 from rfl, show (3 : ℕ) - 2 = 1 from rfl, range'_one,
    show 1 + j = j + 1 by omega]
  have ht := adjE_tail R j
  simp only [cons_append, nil_append] at ht
  rw [ht]
  simp only [pgE, ← hR, cons_append, nil_append, append_assoc]

example : (List.range 5).all (fun j => cprsize (pgProg j) == j + 4) = true := by decide

end PG
end FourColor

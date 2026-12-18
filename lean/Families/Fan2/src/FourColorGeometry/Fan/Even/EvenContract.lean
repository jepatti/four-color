import FourColorGeometry.Fan.FanContract

/-! # Sparse sub-contracts of Franklin's even merge compile, every even n

Franklin's merge of the even fan (hub `n = 2W + 6`) plus the flip edge `dc`, read as kernel
edge indices of `ctrenum (fanProg n)`, is `frCC W = fccP true true true W`.  It is not sparse,
but dropping edges gives three sparse contracts used by the flip route:
`ccA = fccP true false false` (drop the hub edge of v(m+4) and dc),
`ccB = fccP false false true` (drop the hub edge of kf 2 and dc),
`ccC = fccP false true false` (drop both hub edges, keep dc).
`fanP_ctr`: `cfctr` succeeds on the fan program with the mask of `fccP b d l W` whenever
`notSparse l d b = false` (true for A, B, C, false for Franklin's full merge). -/

namespace FourColor

open _root_.List

local notation:max "F" k:max => replicate k false

theorem rotrMask_F (c k : ℕ) : rotrMask c (F k) = F k := by
  simp [rotrMask, rotate_replicate]

theorem F_comm (k : ℕ) (L : List Bool) : false :: (F k ++ L) = F k ++ false :: L := by
  induction k with
  | zero => rfl
  | succ k ih => rw [replicate_succ, cons_append, ih, cons_append]

theorem rotq (c : ℕ) (P Q : List Bool) (hP : P ≠ []) (hc : c = Q.length) :
    rotrMask c (P ++ Q) = Q ++ P := by
  have hl : c < (P ++ Q).length := by
    simp only [length_append]; have := length_pos_of_ne_nil hP; omega
  rw [rotrMask_eq _ _ hl, rotR' (by simp [hc])]

/-! ### The program walk -/

/-- One block `H, R (m + 4)` with any bit on the first new edge. -/
theorem blk_step (W c d : ℕ) (x b : Bool) (X : CProg) (mc : List Bool) (hc : 2 ≤ c)
    (hL : c + 1 + d = 2 * W + 5)
    (h : CtrOK X (F (c - 1) ++ x :: F (d + 1)) mc) :
    CtrOK (.H :: .R (2 * W + 4) :: X) (F c ++ x :: F d) (b :: false :: false :: mc) := by
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
  show CtrOK _ (false :: false :: (F c ++ x :: F d)) _
  apply ctrOK_H (by cases b <;> rfl) (by cases b <;> rfl) rfl
  apply ctrOK_R
  rw [rotrMask_one_left _ _ _ (by simp; omega)]
  have e : (false :: (F c ++ x :: F d)) ++ [false] = F (c + 2 - 1) ++ x :: F (d + 1) := by
    rw [show c + 2 - 1 = c + 1 by omega, replicate_succ, replicate_succ']; simp
  rw [e]; exact h

theorem blocks_ctr (W : ℕ) (x : Bool) (X : CProg) (mc : List Bool) :
    ∀ (bs : List Bool) (c d : ℕ), bs.length + 1 ≤ c → c + 1 + d = 2 * W + 5 →
    CtrOK X (F (c - bs.length) ++ x :: F (d + bs.length)) mc →
    CtrOK (fanBlocks (2 * W) bs.length ++ X) (F c ++ x :: F d)
      (bs.flatMap (fun b => [b, false, false]) ++ mc) := by
  intro bs
  induction bs with
  | nil => intro c d _ _ h; simpa [fanBlocks] using h
  | cons b bs ih =>
    intro c d hc hL h
    rw [length_cons, fanBlocks_succ, flatMap_cons, show 2 * W + 4 = 2 * W + 4 from rfl]
    simp only [cons_append, nil_append]
    apply blk_step W c d x b _ _ (by simp at hc; omega) hL
    apply ih (c - 1) (d + 1) (by simp at hc; omega) (by omega)
    simp only [length_cons] at h
    rw [show c - 1 - bs.length = c - (bs.length + 1) by omega,
      show d + 1 + bs.length = d + (bs.length + 1) by omega]
    exact h

/-- Two `Y` steps eat a `(true, false)` pair of the mask and two ring `false`s. -/
theorem tfY (k : ℕ) (mc : List Bool) : ∀ (j : ℕ) (R : List Bool),
    CtrOK (replicate (k + 2) CpStep.Y) (false :: R) mc →
    CtrOK (replicate (2 * j + k + 2) CpStep.Y) (F (2 * j + 1) ++ R) (tf j ++ mc) := by
  intro j
  induction j with
  | zero => intro R h; simpa [tf] using h
  | succ j ih =>
    intro R h
    rw [show 2 * (j + 1) + k + 2 = (2 * j + k + 2) + 1 + 1 by omega, replicate_succ, replicate_succ,
      tf_succ]
    have e : F (2 * (j + 1) + 1) ++ R = false :: false :: false :: (F (2 * j) ++ R) := by
      rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by omega]; simp [replicate_succ]
    rw [e]
    apply ctrOK_Y rfl
    apply ctrOK_Y rfl
    have := ih R h
    rw [show F (2 * j + 1) ++ R = false :: (F (2 * j) ++ R) by simp [replicate_succ]] at this
    exact this

theorem restP_ctr (W : ℕ) (x d l : Bool) (hs : notSparse l d x = false) :
    CtrOK (fanRest (2 * W)) (F 2 ++ x :: F (2 * W + 2)) (d :: (tf W ++ [l])) := by
  rw [fanRest]
  show CtrOK _ (false :: false :: (x :: F (2 * W + 2))) _
  apply ctrOK_Y (by cases d <;> rfl)
  apply ctrOK_R
  rw [show d :: x :: F (2 * W + 2) = [d, x] ++ F (2 * W + 2) from rfl,
    rotq _ _ _ (by simp) (by simp)]
  have h2 : CtrOK (replicate (0 + 2) CpStep.Y) (false :: (false :: [d, x])) [l] :=
    ctrOK_Y rfl (ctrOK_Y1 hs)
  have := tfY 0 [l] W (false :: [d, x]) h2
  rw [show 2 * W + 0 + 2 = 2 * W + 2 by omega] at this
  rw [show F (2 * W + 2) ++ [d, x] = F (2 * W + 1) ++ false :: [d, x] by
    rw [replicate_succ']; simp]
  exact this

/-- The contract mask of `fccP b d l W`, as a list. -/
def maskP (b d l : Bool) (W : ℕ) : List Bool :=
  [true, false, false, false, false, true, true, false, false, b, false, false, false, false] ++
    ((tf W ++ [true]).flatMap fun c => [c, false, false]) ++ d :: (tf W ++ [l])

theorem length_tf (j : ℕ) : (tf j).length = 2 * j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [tf_succ]; simp [ih]; ring

/-- **`cfctr` succeeds for every sparse choice of the three optional edges.** -/
theorem fanP_ctr (W : ℕ) (b d l : Bool) (hs : notSparse l d b = false) :
    CtrOK (fanProg (2 * W + 6)) (F (2 * W + 7)) (maskP b d l W) := by
  rw [fanProg_eq, maskP]
  simp only [cons_append, nil_append]
  -- 1: H
  show CtrOK _ (false :: false :: F (2 * W + 5)) _
  apply ctrOK_H rfl rfl rfl
  -- 2: R 1
  apply ctrOK_R
  rw [show false :: false :: F (2 * W + 5) = F (2 * W + 7) by simp [replicate_succ], rotrMask_F]
  -- 3: H
  show CtrOK _ (false :: false :: F (2 * W + 5)) _
  apply ctrOK_H rfl rfl rfl
  -- 4: R 2
  apply ctrOK_R
  rw [show false :: true :: F (2 * W + 5) = (false :: true :: F (2 * W + 3)) ++ F 2 by
      rw [show 2 * W + 5 = (2 * W + 3) + 2 by omega, replicate_add]; simp,
    rotq _ _ _ (by simp) (by simp)]
  -- 5: H
  show CtrOK _ (false :: false :: (false :: true :: F (2 * W + 3))) _
  apply ctrOK_H rfl rfl rfl
  -- 6: R (m + 6)
  apply ctrOK_R
  rw [rotrMask_one_left _ _ _ (by simp <;> omega)]
  -- 7: Y
  show CtrOK _ (false :: false :: (true :: (F (2 * W + 3) ++ [false]))) _
  apply ctrOK_Y (by cases b <;> rfl)
  -- 8: R (m + 4)
  apply ctrOK_R
  rw [show b :: true :: (F (2 * W + 3) ++ [false]) = [b, true] ++ (F (2 * W + 3) ++ [false]) from rfl,
    rotq _ _ _ (by simp) (by simp)]
  -- 9: H
  show CtrOK _ (false :: false :: (F (2 * W + 1) ++ [false] ++ [b, true])) _
  apply ctrOK_H rfl rfl rfl
  -- 10: R 1
  apply ctrOK_R
  rw [show false :: false :: (F (2 * W + 1) ++ [false] ++ [b, true]) = (F (2 * W + 4) ++ [b]) ++ [true] by
      simp only [replicate_succ', append_assoc, cons_append, nil_append, singleton_append]
      simp only [F_comm],
    rotq _ _ _ (by simp) (by simp)]
  -- 11: Y
  show CtrOK _ (true :: false :: (F (2 * W + 3) ++ [b])) _
  apply ctrOK_Y rfl
  -- 12: R (m + 4)
  apply ctrOK_R
  rw [rotrMask_one_left _ _ _ (by simp <;> omega)]
  -- blocks
  have hb := blocks_ctr W b (fanRest (2 * W)) (d :: (tf W ++ [l])) (tf W ++ [true]) (2 * W + 3) 1
    (by simp [length_tf]) (by omega) (by
      simp only [length_append, length_tf, length_singleton,
        show 2 * W + 3 - (2 * W + 1) = 2 by omega, show 1 + (2 * W + 1) = 2 * W + 2 by omega]
      exact restP_ctr W b d l hs)
  rw [length_append, length_tf, length_singleton] at hb
  rw [show (F (2 * W + 3) ++ [b]) ++ [false] = F (2 * W + 3) ++ b :: F 1 by simp]
  simpa using hb

end FourColor

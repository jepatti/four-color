import FourColorGeometry.MW.MWProg

/-! # Mixed wheels: the kernel edge list `ctrE` (the port's contract-edge order), every word -/

namespace FourColor
namespace MW

open _root_.List

def cMid (R : ℕ) : ℕ → ℕ → List Bool → List (ℕ × ℕ)
  | _, _, [] => []
  | q, i, true :: m => [(q - 1, R + i), (q - 1, R + i + 1), (q - 2, R + i + 1), (R + i, R + i + 1)] ++
      cMid R (q - 2) (i + 1) m
  | q, i, false :: m => [(q, R + i + 1), (q - 1, R + i + 1), (R + i, R + i + 1)] ++ cMid R (q - 1) (i + 1) m

def cLast (R i : ℕ) : Bool → List (ℕ × ℕ)
  | true => [(2, R + i), (R, R + i)]
  | false => [(R, R + i)]

def cych (hub R : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | 1 => []
  | j + 2 => (hub, R + j + 1) :: cych hub R (j + 1)

def cHub (R j : ℕ) : List (ℕ × ℕ) :=
  [(R + j + 1, R + j + 2), (R, R + j + 2), (if j = 0 then R else R + j, R + j + 2)] ++ cych (R + j + 2) R j

/-- **The kernel edges of the mixed wheel, in `ctrE` order** (`R = rq mid last + 1`). -/
def mwC (mid : List Bool) (last : Bool) : List (ℕ × ℕ) :=
  let R := rq mid last + 1
  [(1, R), (0, R), (2, R), (0, R + 1), (R - 1, R + 1), (R, R + 1)] ++ cMid R (R - 1) 1 mid ++
    cLast R (mid.length + 1) last ++ cHub R mid.length

theorem ctrE_R1 (cp : CProg) (l : List ℕ) (x : ℕ) (K : List ℕ) (hl : l ≠ []) :
    ctrE (.R 1 :: cp) (l ++ [x]) K = ctrE cp (x :: l) K := by
  rw [ctrE, rotr1 _ hl]

theorem ctrE_Y (s : CpStep) (cp : CProg) (a b c : ℕ) (mr K : List ℕ) :
    ctrE (.Y :: s :: cp) (a :: b :: c :: mr) K = (a, c) :: ctrE (s :: cp) (a :: c :: mr) K := rfl

theorem ctrE_H (cp : CProg) (a b c : ℕ) (mr : List ℕ) (k : ℕ) (K : List ℕ) :
    ctrE (.H :: cp) (a :: b :: c :: mr) (k :: K) =
      (b, k) :: (a, k) :: (c, k) :: ctrE cp (a :: k :: c :: mr) K := rfl

theorem cblk_six (X : CProg) (q a b w k : ℕ) (W Z K : List ℕ) :
    ctrE (blkMid true ++ X) (q :: (w :: W ++ (Z ++ [b] ++ [a]))) (k :: K) =
      [(a, w), (a, k), (b, k), (w, k)] ++ ctrE X (b :: k :: w :: (W ++ Z)) K := by
  simp only [blkMid, cons_append, nil_append]
  rw [show q :: w :: (W ++ (Z ++ [b] ++ [a])) = (q :: w :: (W ++ Z ++ [b])) ++ [a] by simp,
    ctrE_R1 _ _ _ _ (by simp), ctrE_Y,
    show a :: w :: (W ++ Z ++ [b]) = (a :: w :: (W ++ Z)) ++ [b] by simp,
    ctrE_R1 _ _ _ _ (by simp), ctrE_H]

theorem cblk_five (X : CProg) (q a w k : ℕ) (W Z K : List ℕ) :
    ctrE (blkMid false ++ X) (q :: (w :: W ++ (Z ++ [a]))) (k :: K) =
      [(q, k), (a, k), (w, k)] ++ ctrE X (a :: k :: w :: (W ++ Z)) K := by
  simp only [blkMid, cons_append, nil_append]
  rw [show q :: w :: (W ++ (Z ++ [a])) = (q :: w :: (W ++ Z)) ++ [a] by simp,
    ctrE_R1 _ _ _ _ (by simp), ctrE_H]

theorem ctrE_six (R q i : ℕ) (hq : 4 ≤ q) (X : CProg) (K : List ℕ) :
    ctrE (blkMid true ++ X) (q :: (wr R i ++ range' 2 (q - 2))) ((R + i + 1) :: K) =
      [(q - 1, R + i), (q - 1, R + i + 1), (q - 2, R + i + 1), (R + i, R + i + 1)] ++
        ctrE X ((q - 2) :: (wr R (i + 1) ++ range' 2 (q - 2 - 2))) K := by
  rw [r2_split2 hq, wr_head, cblk_six, wr_succ, wr_head]; rfl

theorem ctrE_five (R q i : ℕ) (hq : 3 ≤ q) (X : CProg) (K : List ℕ) :
    ctrE (blkMid false ++ X) (q :: (wr R i ++ range' 2 (q - 2))) ((R + i + 1) :: K) =
      [(q, R + i + 1), (q - 1, R + i + 1), (R + i, R + i + 1)] ++
        ctrE X ((q - 1) :: (wr R (i + 1) ++ range' 2 (q - 1 - 2))) K := by
  rw [r2_split1 hq, wr_head, cblk_five, wr_succ, wr_head]; rfl

theorem ctrE_mid (R : ℕ) (last : Bool) (X : CProg) (K : List ℕ) : ∀ (m : List Bool) (q i : ℕ),
    q = rq m last →
    ctrE (m.flatMap blkMid ++ X) (q :: (wr R i ++ range' 2 (q - 2))) (range' (R + i + 1) m.length ++ K) =
      cMid R q i m ++ ctrE X (rq [] last :: (wr R (i + m.length) ++ range' 2 (rq [] last - 2))) K
  | [], q, i, hq => by subst hq; simp [cMid]
  | true :: m, q, i, hq => by
    have h1 := rq_ge m last
    rw [rq_six] at hq
    rw [flatMap_cons, append_assoc, length_cons, range'_succ, cons_append,
      ctrE_six R q i (by omega)]
    simp only [cMid, append_assoc]
    congr 1
    have := ctrE_mid R last X K m (q - 2) (i + 1) (by omega)
    rw [show R + (i + 1) + 1 = R + i + 1 + 1 by omega, show i + 1 + m.length = i + (m.length + 1) by omega] at this
    exact this
  | false :: m, q, i, hq => by
    have h1 := rq_ge m last
    rw [rq_fivec] at hq
    rw [flatMap_cons, append_assoc, length_cons, range'_succ, cons_append,
      ctrE_five R q i (by omega)]
    simp only [cMid, append_assoc]
    congr 1
    have := ctrE_mid R last X K m (q - 1) (i + 1) (by omega)
    rw [show R + (i + 1) + 1 = R + i + 1 + 1 by omega, show i + 1 + m.length = i + (m.length + 1) by omega] at this
    exact this

theorem ctrE_ych (hub R : ℕ) : ∀ j, ctrE (replicate j CpStep.Y) (hub :: wr R j) [] = cych hub R j
  | 0 => by simp [wr, cych, ctrE]
  | 1 => by simp [wr, cych, ctrE]
  | j + 2 => by
    rw [replicate_succ, wr_succ, wr_succ]
    rw [show replicate (j + 1) CpStep.Y = CpStep.Y :: replicate j CpStep.Y from rfl, ctrE_Y,
      ← replicate_succ, ← wr_succ, ctrE_ych hub R (j + 1)]
    rfl

theorem ctrE_hub (R j : ℕ) :
    ctrE (hubTail j) (R :: (range' (R + 1) (j + 1)).reverse) [R + j + 2] = cHub R j := by
  have hrot : rotrL (j + 1) (R :: (R + j + 2) :: (range' (R + 1) j).reverse) = (R + j + 2) :: wr R j := by
    rw [rotrL, wr_eq_last]
    simp only [length_cons, length_reverse, length_range']
    rw [Nat.mod_eq_of_lt (by omega), show j + 1 + 1 - (j + 1) = 1 by omega]
    simp
  simp only [hubTail, cons_append, nil_append]
  rw [range'_1_concat, reverse_append, reverse_singleton, singleton_append]
  cases j with
  | zero => simp [range', ctrE, cych, rotrL, cHub]
  | succ j =>
    rw [range'_1_concat, reverse_append, reverse_singleton, singleton_append, ctrE_H, ctrE,
      show (R + 1 + j) :: (range' (R + 1) j).reverse = (range' (R + 1) (j + 1)).reverse by
        simp [range'_1_concat],
      show R + 1 + (j + 1) = R + (j + 1) + 1 by omega, hrot, ctrE_ych]
    simp only [cHub, Nat.add_one_ne_zero, if_false, cons_append, nil_append]
    rw [show R + 1 + j = R + (j + 1) by omega]

theorem ctrE_lastHub (R j : ℕ) (last : Bool) :
    ctrE (blkLast last ++ hubTail j) (rq [] last :: (wr R (j + 1) ++ range' 2 (rq [] last - 2)))
      [R + j + 2] = cLast R (j + 1) last ++ cHub R j := by
  have common : ctrE (.R 1 :: .Y :: hubTail j) (2 :: wr R (j + 1)) [R + j + 2] =
      [(R, R + (j + 1))] ++ cHub R j := by
    rw [wr_eq_last, ← cons_append, ctrE_R1 _ _ _ _ (by simp), range'_1_concat, reverse_append,
      reverse_singleton, singleton_append, hubTail, cons_append, ctrE_Y, ← cons_append, ← hubTail,
      show (R + 1 + j) :: (range' (R + 1) j).reverse = (range' (R + 1) (j + 1)).reverse by
        simp [range'_1_concat], ctrE_hub, show R + 1 + j = R + (j + 1) by omega]
    rfl
  cases last with
  | true =>
    rw [show rq [] true = 3 from rfl, show (3 : ℕ) - 2 = 1 from rfl, range'_one]
    simp only [blkLast, cons_append, nil_append]
    rw [
      show 3 :: (wr R (j + 1) ++ [2]) = (3 :: wr R (j + 1)) ++ [2] by simp, ctrE_R1 _ _ _ _ (by simp),
      wr_head, ctrE_Y, ← wr_head, common]
    rfl
  | false =>
    rw [show rq [] false = 2 from rfl, show (2 : ℕ) - 2 = 0 from rfl, range'_zero, append_nil]
    simp only [blkLast, cons_append, nil_append]
    rw [common]
    rfl

/-- **The kernel edge list of the mixed wheel program, in closed recursive form.** -/
theorem ctrE_mw (mid : List Bool) (last : Bool) (hm : mid ≠ []) :
    ctrE (mwProg mid last) (range (rq mid last + 1)) (range' (rq mid last + 1) (mid.length + 3)) =
      mwC mid last := by
  set R := rq mid last + 1 with hR
  have hl1 := length_pos_of_ne_nil hm
  have h4 : mid.length + 3 ≤ R := by have := rq_ge mid last; have := length_pos_of_ne_nil hm; omega
  have er : range R = 0 :: 1 :: 2 :: (range' 3 (R - 3)) := by
    rw [range_eq_range', show R = 3 + (R - 3) by omega, ← range'_append]; simp [range']
  have ek : range' R (mid.length + 3) = R :: (R + 1) :: (range' (R + 1 + 1) mid.length ++ [R + mid.length + 2]) := by
    rw [show mid.length + 3 = (mid.length + 1) + 1 + 1 by omega, range'_succ, range'_succ, range'_1_concat,
      show R + 1 + 1 + mid.length = R + mid.length + 2 by omega]
  rw [er, ek]
  simp only [mwProg, cons_append, nil_append]
  rw [ctrE_H]
  have e2 : (range' 3 (R - 3)) = range' 3 (R - 4) ++ [R - 1] := by
    rw [show R - 3 = (R - 4) + 1 by omega, range'_1_concat]; congr 2; omega
  rw [e2, show 0 :: R :: 2 :: (range' 3 (R - 4) ++ [R - 1]) = (0 :: R :: 2 :: range' 3 (R - 4)) ++ [R - 1] by simp,
    ctrE_R1 _ _ _ _ (by simp), ctrE_H]
  have ering : (R - 1) :: (R + 1) :: R :: 2 :: range' 3 (R - 4) =
      (R - 1) :: (wr R 1 ++ range' 2 ((R - 1) - 2)) := by
    rw [show (R - 1) - 2 = (R - 4) + 1 by omega, range'_succ]; simp [wr, range']
  rw [ering]
  rw [ctrE_mid R last _ [R + mid.length + 2] mid (R - 1) 1 (by omega),
    show 1 + mid.length = mid.length + 1 by omega, ctrE_lastHub]
  simp only [mwC, ← hR, cons_append, nil_append, append_assoc]

end MW
end FourColor

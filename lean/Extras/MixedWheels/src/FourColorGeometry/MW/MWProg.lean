import FourColorGeometry.Franklin.FrEdges

/-! # Mixed wheels: the construction program and its face adjacency, for every face word

A *mixed wheel* is a hub of degree `n` whose wheel faces `w_0 … w_{n-1}` are hexagons (`true`) or
pentagons (`false`), with `w_0` a hexagon: face word `true :: mid ++ [last]`, `n = mid.length + 2`.
Ring faces: one corner `c_i` between `w_i` and `w_{i+1}`, one private face `p_i` for each hexagon.

`mwProg mid last` builds it with rotations `R 1` only (one block per wheel face).  `adjE_mw`
evaluates the port's edge fold in closed recursive form `mwE`: ring faces are named `0 … R-1`
(forward order `c_0 = 0`, then `R-1, R-2, …` round the wheel, `c_{n-1} = 2`, `p_0 = 1`), wheel
faces `R + i`, hub `R + n`. -/

namespace FourColor
namespace MW

open _root_.List

def blkMid : Bool → CProg
  | true => [.R 1, .Y, .R 1, .H]
  | false => [.R 1, .H]

def blkLast : Bool → CProg
  | true => [.R 1, .Y, .R 1, .Y]
  | false => [.R 1, .Y]

def hubTail (j : ℕ) : CProg := [.H, .R (j + 1)] ++ replicate j .Y

/-- **The mixed wheel program**, wheel faces `true :: mid ++ [last]`. -/
def mwProg (mid : List Bool) (last : Bool) : CProg :=
  [.H, .R 1, .H] ++ (mid.flatMap blkMid ++ (blkLast last ++ hubTail mid.length))

/-- ring faces peeled by the blocks -/
def pk (b : Bool) : ℕ := if b then 2 else 1

def rq (m : List Bool) (last : Bool) : ℕ := 1 + (m.map pk).sum + pk last

/-! ### Sizes -/

theorem pk_pos (b : Bool) : 1 ≤ pk b := by cases b <;> simp [pk]

theorem cprsize_blkMid (b : Bool) (X : CProg) : cprsize (blkMid b ++ X) = cprsize X + (pk b - 1) := by
  cases b <;> simp [blkMid, cprsize, pk]

theorem cpksize_blkMid (b : Bool) (X : CProg) : cpksize (blkMid b ++ X) = cpksize X + 1 := by
  cases b <;> simp [blkMid, cpksize]

theorem cprsize_mid (X : CProg) : ∀ m : List Bool,
    cprsize (m.flatMap blkMid ++ X) + m.length = (m.map pk).sum + cprsize X
  | [] => by simp
  | b :: m => by
    have ih := cprsize_mid X m
    have := pk_pos b
    rw [flatMap_cons, append_assoc, cprsize_blkMid]
    simp only [map_cons, sum_cons, length_cons]; omega

theorem cpksize_mid (X : CProg) : ∀ m : List Bool,
    cpksize (m.flatMap blkMid ++ X) = m.length + cpksize X
  | [] => by simp
  | b :: m => by
    rw [flatMap_cons, append_assoc, cpksize_blkMid, cpksize_mid X m]; simp; omega

theorem cprsize_Ys' : ∀ j, cprsize (replicate j CpStep.Y) = j + 2
  | 0 => rfl
  | j + 1 => by rw [replicate_succ]; simp only [cprsize]; rw [cprsize_Ys' j]

theorem cpksize_Ys' : ∀ j, cpksize (replicate j CpStep.Y) = 0
  | 0 => rfl
  | j + 1 => by rw [replicate_succ]; simp only [cpksize]; rw [cpksize_Ys' j]

theorem cprsize_hubTail (j : ℕ) : cprsize (hubTail j) = j + 2 := by
  simp only [hubTail, cons_append, nil_append, cprsize]; exact cprsize_Ys' j

theorem cpksize_hubTail (j : ℕ) : cpksize (hubTail j) = 1 := by
  simp only [hubTail, cons_append, nil_append, cpksize]; rw [cpksize_Ys']

theorem cprsize_blkLast (b : Bool) (X : CProg) : cprsize (blkLast b ++ X) = cprsize X + pk b := by
  cases b <;> simp [blkLast, cprsize, pk]

theorem cpksize_blkLast (b : Bool) (X : CProg) : cpksize (blkLast b ++ X) = cpksize X := by
  cases b <;> simp [blkLast, cpksize]

/-- ring size: `n + (number of hexagons)` -/
theorem cprsize_mw (mid : List Bool) (last : Bool) :
    cprsize (mwProg mid last) = rq mid last + 1 := by
  have h := cprsize_mid (blkLast last ++ hubTail mid.length) mid
  rw [cprsize_blkLast, cprsize_hubTail] at h
  simp only [mwProg, cons_append, nil_append, cprsize, rq]; omega

theorem cpksize_mw (mid : List Bool) (last : Bool) :
    cpksize (mwProg mid last) = mid.length + 3 := by
  simp only [mwProg, cons_append, nil_append, cpksize]
  rw [cpksize_mid, cpksize_blkLast, cpksize_hubTail]

theorem RYH_mw (mid : List Bool) (last : Bool) : RYH (mwProg mid last) := by
  intro s hs
  simp only [mwProg, hubTail, mem_append, mem_cons, mem_flatMap, mem_replicate, not_mem_nil, or_false] at hs
  rcases hs with (rfl | rfl | rfl) | ⟨b, -, hb⟩ | hb | (rfl | rfl) | ⟨-, rfl⟩
  all_goals first | exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inl rfl) | exact Or.inl ⟨_, rfl⟩ | skip
  · cases b <;> simp [blkMid] at hb <;> rcases hb with rfl | rfl | rfl | rfl <;> simp
  · cases last <;> simp [blkLast] at hb <;> rcases hb with rfl | rfl | rfl | rfl <;> simp

theorem mw_isConfig (mid : List Bool) (last : Bool) (hm : mid ≠ []) : ConfigProg (mwProg mid last) := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rcases RYH_mw mid last s hs with ⟨n, rfl⟩ | rfl | rfl <;> trivial
  · obtain ⟨j, hj⟩ : ∃ j, mid.length = j + 1 := ⟨mid.length - 1, by
      have := length_pos_of_ne_nil hm; omega⟩
    simp only [mwProg, hubTail, hj, getLast?_append, replicate_succ']
    simp

/-! ### The edge fold in closed recursive form -/

/-- wheel names `R+i, …, R` -/
def wr (R i : ℕ) : List ℕ := (range' R (i + 1)).reverse

def eMid (R : ℕ) : ℕ → ℕ → List Bool → List (ℕ × ℕ)
  | _, _, [] => []
  | q, i, true :: m => [(q, q - 1), (q, R + i), (q - 1, q - 2), (q - 1, R + i + 1), (q - 1, R + i)] ++
      eMid R (q - 2) (i + 1) m
  | q, i, false :: m => [(q, q - 1), (q, R + i + 1), (q, R + i)] ++ eMid R (q - 1) (i + 1) m

def eLast (R i : ℕ) : Bool → List (ℕ × ℕ)
  | true => [(3, 2), (3, R + i), (2, R), (2, R + i)]
  | false => [(2, R), (2, R + i)]

/-- the closing `Y` chain round the hub -/
def ych (hub R : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(hub, R)]
  | j + 1 => (R + j + 1, hub) :: (R + j + 1, R + j) :: ych hub R j

def eHub (R j : ℕ) : List (ℕ × ℕ) :=
  [(R + j + 1, R), (R + j + 1, R + j + 2), (R + j + 1, if j = 0 then R else R + j)] ++ ych (R + j + 2) R j

/-- **The face-adjacency edges of the mixed wheel** (`R = rq mid last + 1`). -/
def mwE (mid : List Bool) (last : Bool) : List (ℕ × ℕ) :=
  let R := rq mid last + 1
  [(1, 0), (1, R), (1, 2), (0, R - 1), (0, R + 1), (0, R)] ++ eMid R (R - 1) 1 mid ++
    eLast R (mid.length + 1) last ++ eHub R mid.length

theorem rotr1 {L : List ℕ} (x : ℕ) (hL : L ≠ []) : rotrL 1 (L ++ [x]) = x :: L := by
  have := frRotApp (n := 1) (P := L) (Q := [x]) rfl (length_pos_of_ne_nil hL)
  simpa using this

theorem wr_succ (R i : ℕ) : wr R (i + 1) = (R + i + 1) :: wr R i := by
  simp [wr, range'_concat]; omega

theorem wr_ne (R i : ℕ) : wr R i ≠ [] := by simp [wr]

theorem wr_eq_last (R i : ℕ) : wr R i = (range' (R + 1) i).reverse ++ [R] := by
  simp [wr, range'_succ]

theorem r2_split {q : ℕ} (hq : 3 ≤ q) : range' 2 (q - 2) = range' 2 (q - 3) ++ [q - 1] := by
  rw [show q - 2 = (q - 3) + 1 by omega, range'_concat]; congr 2; omega

theorem wr_head (R i : ℕ) : wr R i = (R + i) :: (range' R i).reverse := by
  simp [wr, range'_concat]

theorem adjE_R1 (cp : CProg) (l : List ℕ) (x : ℕ) (K : List ℕ) (hl : l ≠ []) :
    adjE (.R 1 :: cp) (l ++ [x]) K = adjE cp (x :: l) K := by
  rw [adjE, rotr1 _ hl]

theorem adjE_Y (cp : CProg) (a b c : ℕ) (mr K : List ℕ) :
    adjE (.Y :: cp) (a :: b :: c :: mr) K = (b, a) :: (b, c) :: adjE cp (a :: c :: mr) K := rfl

theorem adjE_H (cp : CProg) (a b c : ℕ) (mr : List ℕ) (k : ℕ) (K : List ℕ) :
    adjE (.H :: cp) (a :: b :: c :: mr) (k :: K) =
      (b, a) :: (b, k) :: (b, c) :: adjE cp (a :: k :: c :: mr) K := rfl

theorem blk_six (X : CProg) (q a b w k : ℕ) (W Z K : List ℕ) :
    adjE (blkMid true ++ X) (q :: (w :: W ++ (Z ++ [b] ++ [a]))) (k :: K) =
      [(q, a), (q, w), (a, b), (a, k), (a, w)] ++ adjE X (b :: k :: w :: (W ++ Z)) K := by
  simp only [blkMid, cons_append, nil_append]
  rw [show q :: w :: (W ++ (Z ++ [b] ++ [a])) = (q :: w :: (W ++ Z ++ [b])) ++ [a] by simp,
    adjE_R1 _ _ _ _ (by simp), adjE_Y,
    show a :: w :: (W ++ Z ++ [b]) = (a :: w :: (W ++ Z)) ++ [b] by simp,
    adjE_R1 _ _ _ _ (by simp), adjE_H]

theorem blk_five (X : CProg) (q a w k : ℕ) (W Z K : List ℕ) :
    adjE (blkMid false ++ X) (q :: (w :: W ++ (Z ++ [a]))) (k :: K) =
      [(q, a), (q, k), (q, w)] ++ adjE X (a :: k :: w :: (W ++ Z)) K := by
  simp only [blkMid, cons_append, nil_append]
  rw [show q :: w :: (W ++ (Z ++ [a])) = (q :: w :: (W ++ Z)) ++ [a] by simp,
    adjE_R1 _ _ _ _ (by simp), adjE_H]

theorem r2_split2 {q : ℕ} (hq : 4 ≤ q) :
    range' 2 (q - 2) = range' 2 (q - 2 - 2) ++ [q - 2] ++ [q - 1] := by
  rw [show q - 2 = (q - 4) + 1 + 1 by omega, range'_1_concat, range'_1_concat]
  congr 3 <;> omega

theorem r2_split1 {q : ℕ} (hq : 3 ≤ q) : range' 2 (q - 2) = range' 2 (q - 1 - 2) ++ [q - 1] := by
  rw [show q - 2 = (q - 3) + 1 by omega, range'_1_concat]
  congr 2 <;> omega

theorem adjE_six (R q i : ℕ) (hq : 4 ≤ q) (X : CProg) (K : List ℕ) :
    adjE (blkMid true ++ X) (q :: (wr R i ++ range' 2 (q - 2))) ((R + i + 1) :: K) =
      [(q, q - 1), (q, R + i), (q - 1, q - 2), (q - 1, R + i + 1), (q - 1, R + i)] ++
        adjE X ((q - 2) :: (wr R (i + 1) ++ range' 2 (q - 2 - 2))) K := by
  rw [r2_split2 hq, wr_head, blk_six, wr_succ, wr_head]; rfl

theorem adjE_five (R q i : ℕ) (hq : 3 ≤ q) (X : CProg) (K : List ℕ) :
    adjE (blkMid false ++ X) (q :: (wr R i ++ range' 2 (q - 2))) ((R + i + 1) :: K) =
      [(q, q - 1), (q, R + i + 1), (q, R + i)] ++
        adjE X ((q - 1) :: (wr R (i + 1) ++ range' 2 (q - 1 - 2))) K := by
  rw [r2_split1 hq, wr_head, blk_five, wr_succ, wr_head]; rfl

theorem rq_six (m : List Bool) (last : Bool) : rq (true :: m) last = rq m last + 2 := by
  simp [rq, pk]; omega

theorem rq_fivec (m : List Bool) (last : Bool) : rq (false :: m) last = rq m last + 1 := by
  simp [rq, pk]; omega

theorem rq_cons (b : Bool) (m : List Bool) (last : Bool) : rq (b :: m) last = rq m last + pk b := by
  simp [rq]; omega

theorem rq_ge (m : List Bool) (last : Bool) : m.length + 2 ≤ rq m last := by
  have : m.length ≤ (m.map pk).sum := by
    induction m with
    | nil => simp
    | cons c m ih => have := pk_pos c; simp; omega
  have := pk_pos last; simp [rq]; omega

theorem adjE_mid (R : ℕ) (last : Bool) (X : CProg) (K : List ℕ) : ∀ (m : List Bool) (q i : ℕ),
    q = rq m last →
    adjE (m.flatMap blkMid ++ X) (q :: (wr R i ++ range' 2 (q - 2))) (range' (R + i + 1) m.length ++ K) =
      eMid R q i m ++ adjE X (rq [] last :: (wr R (i + m.length) ++ range' 2 (rq [] last - 2))) K
  | [], q, i, hq => by subst hq; simp [eMid]
  | true :: m, q, i, hq => by
    have h1 := rq_ge m last
    rw [rq_six] at hq
    rw [flatMap_cons, append_assoc, length_cons, range'_succ, cons_append,
      adjE_six R q i (by omega)]
    simp only [eMid, append_assoc]
    congr 1
    have := adjE_mid R last X K m (q - 2) (i + 1) (by omega)
    rw [show R + (i + 1) + 1 = R + i + 1 + 1 by omega, show i + 1 + m.length = i + (m.length + 1) by omega] at this
    exact this
  | false :: m, q, i, hq => by
    have h1 := rq_ge m last
    rw [rq_fivec] at hq
    rw [flatMap_cons, append_assoc, length_cons, range'_succ, cons_append,
      adjE_five R q i (by omega)]
    simp only [eMid, append_assoc]
    congr 1
    have := adjE_mid R last X K m (q - 1) (i + 1) (by omega)
    rw [show R + (i + 1) + 1 = R + i + 1 + 1 by omega, show i + 1 + m.length = i + (m.length + 1) by omega] at this
    exact this

theorem adjE_ych (hub R : ℕ) : ∀ j, adjE (replicate j CpStep.Y) (hub :: wr R j) [] = ych hub R j
  | 0 => by simp [wr, ych, adjE]
  | j + 1 => by
    rw [replicate_succ, wr_succ]
    have hw : wr R j = (R + j) :: (range' R j).reverse := by simp [wr, range'_concat]
    rw [hw]
    show (R + j + 1, hub) :: (R + j + 1, R + j) :: adjE (replicate j CpStep.Y) (hub :: (R + j) ::
      (range' R j).reverse) [] = _
    rw [← hw, adjE_ych hub R j]; rfl

theorem adjE_hub (R j : ℕ) :
    adjE (hubTail j) (R :: (range' (R + 1) (j + 1)).reverse) [R + j + 2] = eHub R j := by
  have hrot : rotrL (j + 1) (R :: (R + j + 2) :: (range' (R + 1) j).reverse) = (R + j + 2) :: wr R j := by
    rw [rotrL, wr_eq_last]
    simp only [length_cons, length_reverse, length_range']
    rw [Nat.mod_eq_of_lt (by omega), show j + 1 + 1 - (j + 1) = 1 by omega]
    simp
  simp only [hubTail, cons_append, nil_append]
  rw [range'_1_concat, reverse_append, reverse_singleton, singleton_append]
  cases j with
  | zero => simp [range', adjE, ych, rotrL, eHub]
  | succ j =>
    rw [range'_1_concat, reverse_append, reverse_singleton, singleton_append, adjE_H, adjE,
      show (R + 1 + j) :: (range' (R + 1) j).reverse = (range' (R + 1) (j + 1)).reverse by
        simp [range'_1_concat],
      show R + 1 + (j + 1) = R + (j + 1) + 1 by omega, hrot, adjE_ych]
    simp only [eHub, Nat.add_one_ne_zero, if_false, cons_append, nil_append]
    rw [show R + 1 + j = R + (j + 1) by omega]

theorem adjE_lastHub (R j : ℕ) (last : Bool) :
    adjE (blkLast last ++ hubTail j) (rq [] last :: (wr R (j + 1) ++ range' 2 (rq [] last - 2)))
      [R + j + 2] = eLast R (j + 1) last ++ eHub R j := by
  have common : adjE (.R 1 :: .Y :: hubTail j) (2 :: wr R (j + 1)) [R + j + 2] =
      [(2, R), (2, R + (j + 1))] ++ eHub R j := by
    rw [wr_eq_last, ← cons_append, adjE_R1 _ _ _ _ (by simp), range'_1_concat, reverse_append,
      reverse_singleton, singleton_append, adjE_Y,
      show (R + 1 + j) :: (range' (R + 1) j).reverse = (range' (R + 1) (j + 1)).reverse by
        simp [range'_1_concat], adjE_hub, show R + 1 + j = R + (j + 1) by omega]
    rfl
  cases last with
  | true =>
    rw [show rq [] true = 3 from rfl, show (3 : ℕ) - 2 = 1 from rfl, range'_one]
    simp only [blkLast, cons_append, nil_append]
    rw [
      show 3 :: (wr R (j + 1) ++ [2]) = (3 :: wr R (j + 1)) ++ [2] by simp, adjE_R1 _ _ _ _ (by simp),
      wr_head, adjE_Y, ← wr_head, common]
    rfl
  | false =>
    rw [show rq [] false = 2 from rfl, show (2 : ℕ) - 2 = 0 from rfl, range'_zero, append_nil]
    simp only [blkLast, cons_append, nil_append]
    rw [common]
    rfl

/-- **The edge fold of the mixed wheel program, in closed recursive form.** -/
theorem adjE_mw (mid : List Bool) (last : Bool) (hm : mid ≠ []) :
    adjE (mwProg mid last) (range (rq mid last + 1)) (range' (rq mid last + 1) (mid.length + 3)) =
      mwE mid last := by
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
  rw [adjE_H]
  have e2 : (range' 3 (R - 3)) = range' 3 (R - 4) ++ [R - 1] := by
    rw [show R - 3 = (R - 4) + 1 by omega, range'_1_concat]; congr 2; omega
  rw [e2, show 0 :: R :: 2 :: (range' 3 (R - 4) ++ [R - 1]) = (0 :: R :: 2 :: range' 3 (R - 4)) ++ [R - 1] by simp,
    adjE_R1 _ _ _ _ (by simp), adjE_H]
  have ering : (R - 1) :: (R + 1) :: R :: 2 :: range' 3 (R - 4) =
      (R - 1) :: (wr R 1 ++ range' 2 ((R - 1) - 2)) := by
    rw [show (R - 1) - 2 = (R - 4) + 1 by omega, range'_succ]; simp [wr, range']
  rw [ering]
  rw [adjE_mid R last _ [R + mid.length + 2] mid (R - 1) 1 (by omega),
    show 1 + mid.length = mid.length + 1 by omega, adjE_lastHub]
  simp only [mwE, ← hR, cons_append, nil_append, append_assoc]

end MW
end FourColor

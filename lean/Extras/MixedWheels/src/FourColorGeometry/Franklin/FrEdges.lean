import FourColorGeometry.Fan.FanEdges
import FourColorGeometry.Fan.CtrEdges

/-! # Franklin's wheel `6^(n-2) 5 5` round a hub of degree `n = m + 5`: program and face adjacency

Faces: ring `0 .. 2m+7`, kernel `kn m i = 2m+8+i` (`i ≤ m+2` sixes, `m+3`, `m+4` fives, `m+5` hub).
`adjE_frN` evaluates the edge fold of `frN m` in closed form `frE m`. -/

namespace FourColor

open _root_.List

abbrev kn (m i : ℕ) : ℕ := 2 * m + 8 + i

/-- kernel names `kn j, …, kn 0` -/
def kd (m : ℕ) : ℕ → List ℕ
  | 0 => [kn m 0]
  | j + 1 => kn m (j + 1) :: kd m j

def frBlk (m t : ℕ) : CProg := [.R 3, .H, .R (2 * m + 6 - t), .Y]

def frBlocks (m : ℕ) : ℕ → ℕ → CProg
  | _, 0 => []
  | j, i + 1 => frBlk m j ++ frBlocks m (j + 1) i

def frTail (m : ℕ) : CProg := [.R 2, .H, .R 1, .H, .R 1, .Y, .H, .R (m + 4)] ++ replicate (m + 3) CpStep.Y

/-- **Franklin's wheel, hub degree `m + 5`.** -/
def frN (m : ℕ) : CProg := [.H, .R 2, .H, .R (2 * m + 7), .Y] ++ frBlocks m 0 (m + 1) ++ frTail m

def frBlkE (m t : ℕ) : List (ℕ × ℕ) :=
  [(2 * m + 5 - 2 * t, 2 * m + 4 - 2 * t), (2 * m + 5 - 2 * t, kn m (t + 2)),
   (2 * m + 5 - 2 * t, 2 * m + 6 - 2 * t), (2 * m + 6 - 2 * t, kn m (t + 2)), (2 * m + 6 - 2 * t, kn m (t + 1))]

def frBlocksE (m : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | j, i + 1 => frBlkE m j ++ frBlocksE m (j + 1) i

/-- the closing `Y` chain round the hub -/
def frYchE (m : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => [(kn m (m + 5), kn m 0)]
  | j + 1 => (kn m (j + 1), kn m (m + 5)) :: (kn m (j + 1), kn m j) :: frYchE m j

def frHeadE (m : ℕ) : List (ℕ × ℕ) :=
  [(1, 0), (1, kn m 0), (1, 2), (2 * m + 7, 2 * m + 6), (2 * m + 7, kn m 1), (2 * m + 7, 0),
   (0, kn m 1), (0, kn m 0)]

def frTailE (m : ℕ) : List (ℕ × ℕ) :=
  [(4, 3), (4, kn m (m + 3)), (4, kn m (m + 2)), (3, 2), (3, kn m (m + 4)), (3, kn m (m + 3)),
   (2, kn m 0), (2, kn m (m + 4)), (kn m (m + 4), kn m 0), (kn m (m + 4), kn m (m + 5)),
   (kn m (m + 4), kn m (m + 3))] ++ frYchE m (m + 3)

/-- **The face-adjacency edges of Franklin's wheel**, hub degree `m + 5`. -/
def frE (m : ℕ) : List (ℕ × ℕ) := frHeadE m ++ frBlocksE m 0 (m + 1) ++ frTailE m

end FourColor

namespace FourColor
open _root_.List

theorem frRotApp {P Q : List ℕ} {n : ℕ} (hn : n = Q.length) (hP : 0 < P.length) :
    rotrL n (P ++ Q) = Q ++ P := by
  subst hn
  rw [rotrL, Nat.mod_eq_of_lt (by simp; omega)]
  have : (P ++ Q).length - Q.length = P.length := by simp
  rw [this]
  exact rotate_append_length_eq P Q

@[simp] theorem length_kd (m : ℕ) : ∀ j, (kd m j).length = j + 1
  | 0 => rfl
  | j + 1 => by simp [kd, length_kd m j]

theorem kd_eq (m : ℕ) : ∀ j, ∃ t, kd m j = kn m j :: t
  | 0 => ⟨[], rfl⟩
  | j + 1 => ⟨kd m j, rfl⟩

theorem adjE_ych (m : ℕ) : ∀ j, adjE (replicate j CpStep.Y) (kn m (m + 5) :: kd m j) [] = frYchE m j
  | 0 => rfl
  | j + 1 => by
    obtain ⟨t, ht⟩ := kd_eq m j
    rw [replicate_succ]
    show adjE (.Y :: replicate j CpStep.Y) (kn m (m + 5) :: kn m (j + 1) :: kd m j) [] = _
    rw [ht]
    show (kn m (j + 1), kn m (m + 5)) :: (kn m (j + 1), kn m j) ::
      adjE (replicate j CpStep.Y) (kn m (m + 5) :: kn m j :: t) [] = _
    rw [← ht, adjE_ych m j]; rfl

/-- one block -/
theorem adjE_blk (m j : ℕ) (hj : j ≤ m) (X : CProg) (K : List ℕ) :
    adjE (frBlk m j ++ X) (kd m (j + 1) ++ range' 2 (2 * m + 5 - 2 * j)) (kn m (j + 2) :: K) =
      frBlkE m j ++ adjE X (kd m (j + 2) ++ range' 2 (2 * m + 3 - 2 * j)) K := by
  have e1 : range' 2 (2 * m + 5 - 2 * j) =
      range' 2 (2 * m + 2 - 2 * j) ++ [2 * m + 4 - 2 * j, 2 * m + 5 - 2 * j, 2 * m + 6 - 2 * j] := by
    rw [show 2 * m + 5 - 2 * j = (2 * m + 2 - 2 * j) + 3 by omega, ← range'_append]
    simp [range'_succ]; omega
  rw [e1, ← append_assoc]
  show adjE (frBlk m j ++ X) _ _ = _
  simp only [frBlk, cons_append, nil_append]
  show adjE (.H :: .R (2 * m + 6 - j) :: .Y :: X)
    (rotrL 3 ((kd m (j + 1) ++ range' 2 (2 * m + 2 - 2 * j)) ++
      [2 * m + 4 - 2 * j, 2 * m + 5 - 2 * j, 2 * m + 6 - 2 * j])) (kn m (j + 2) :: K) = _
  rw [frRotApp (n := 3) (by simp) (by simp)]
  obtain ⟨t, ht⟩ := kd_eq m j
  show (2 * m + 5 - 2 * j, 2 * m + 4 - 2 * j) :: (2 * m + 5 - 2 * j, kn m (j + 2)) ::
    (2 * m + 5 - 2 * j, 2 * m + 6 - 2 * j) ::
    adjE (.R (2 * m + 6 - j) :: .Y :: X) ((2 * m + 4 - 2 * j) :: kn m (j + 2) :: (2 * m + 6 - 2 * j) ::
      (kd m (j + 1) ++ range' 2 (2 * m + 2 - 2 * j))) K = _
  simp only [frBlkE, cons_append, nil_append]
  congr 3
  show adjE (.Y :: X) (rotrL (2 * m + 6 - j) ([2 * m + 4 - 2 * j] ++ (kn m (j + 2) :: (2 * m + 6 - 2 * j) ::
      (kd m (j + 1) ++ range' 2 (2 * m + 2 - 2 * j))))) K = _
  rw [frRotApp (n := 2 * m + 6 - j) (P := [2 * m + 4 - 2 * j]) (by simp; omega) (by simp)]
  show adjE (.Y :: X) (kn m (j + 2) :: (2 * m + 6 - 2 * j) :: (kn m (j + 1) :: kd m j ++
    range' 2 (2 * m + 2 - 2 * j)) ++ [2 * m + 4 - 2 * j]) K = _
  rw [ht]
  show (2 * m + 6 - 2 * j, kn m (j + 2)) :: (2 * m + 6 - 2 * j, kn m (j + 1)) ::
    adjE X (kn m (j + 2) :: (kn m (j + 1) :: (kn m j :: t ++ range' 2 (2 * m + 2 - 2 * j)) ++
      [2 * m + 4 - 2 * j])) K = _
  congr 2
  rw [← ht]
  have e2 : range' 2 (2 * m + 3 - 2 * j) = range' 2 (2 * m + 2 - 2 * j) ++ [2 * m + 4 - 2 * j] := by
    rw [show 2 * m + 3 - 2 * j = (2 * m + 2 - 2 * j) + 1 by omega, range'_concat]
    simp; omega
  rw [e2]; simp [kd]

end FourColor

namespace FourColor
open _root_.List

theorem adjE_frBlocks (m : ℕ) (X : CProg) : ∀ i j, j + i = m + 1 →
    adjE (frBlocks m j i ++ X) (kd m (j + 1) ++ range' 2 (2 * m + 5 - 2 * j)) (range' (kn m (j + 2)) (m + 4 - j)) =
      frBlocksE m j i ++ adjE X (kd m (m + 2) ++ range' 2 3) (range' (kn m (m + 3)) 3) := by
  intro i
  induction i with
  | zero =>
    intro j hj; obtain rfl : j = m + 1 := by omega
    simp only [frBlocks, frBlocksE, nil_append]
    rw [show 2 * m + 5 - 2 * (m + 1) = 3 by omega, show m + 4 - (m + 1) = 3 by omega]
  | succ i ih =>
    intro j hj
    simp only [frBlocks, frBlocksE, append_assoc]
    rw [show m + 4 - j = (m + 3 - j) + 1 by omega, range'_succ, adjE_blk m j (by omega)]
    congr 1
    have := ih (j + 1) (by omega)
    rw [show 2 * m + 5 - 2 * (j + 1) = 2 * m + 3 - 2 * j by omega, show m + 4 - (j + 1) = m + 3 - j by omega,
      show kn m (j + 1 + 2) = kn m (j + 2) + 1 by unfold kn; omega] at this
    exact this

def kd1 (m : ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => kn m (j + 1) :: kd1 m j

theorem kd_split (m : ℕ) : ∀ j, kd m j = kd1 m j ++ [kn m 0]
  | 0 => rfl
  | j + 1 => by simp [kd, kd1, kd_split m j]

@[simp] theorem length_kd1 (m : ℕ) : ∀ j, (kd1 m j).length = j
  | 0 => rfl
  | j + 1 => by simp [kd1, length_kd1 m j]

theorem adjE_tail (m : ℕ) :
    adjE (frTail m) (kd m (m + 2) ++ range' 2 3) (range' (kn m (m + 3)) 3) = frTailE m := by
  simp only [frTail, cons_append, nil_append]
  show adjE (.H :: .R 1 :: .H :: .R 1 :: .Y :: .H :: .R (m + 4) :: replicate (m + 3) CpStep.Y)
    (rotrL 2 (kd m (m + 2) ++ [2, 3, 4])) (range' (kn m (m + 3)) 3) = _
  rw [show kd m (m + 2) ++ [2, 3, 4] = (kd m (m + 2) ++ [2]) ++ [3, 4] by simp, frRotApp (n := 2) (by simp) (by simp)]
  rw [show range' (kn m (m + 3)) 3 = [kn m (m + 3), kn m (m + 4), kn m (m + 5)] by simp [range'_succ, kn] <;> omega]
  have hk : kd m (m + 2) = kn m (m + 2) :: kd m (m + 1) := rfl
  rw [hk]
  show (4, 3) :: (4, kn m (m + 3)) :: (4, kn m (m + 2)) :: adjE (.R 1 :: .H :: .R 1 :: .Y :: .H :: .R (m + 4) ::
    replicate (m + 3) CpStep.Y) (3 :: kn m (m + 3) :: (kn m (m + 2) :: kd m (m + 1) ++ [2]))
      [kn m (m + 4), kn m (m + 5)] = _
  simp only [frTailE, cons_append, nil_append]
  congr 3
  show adjE (.H :: .R 1 :: .Y :: .H :: .R (m + 4) :: replicate (m + 3) CpStep.Y)
    (rotrL 1 ((3 :: kn m (m + 3) :: kn m (m + 2) :: kd m (m + 1)) ++ [2])) [kn m (m + 4), kn m (m + 5)] = _
  rw [frRotApp (n := 1) (by simp) (by simp)]
  show (3, 2) :: (3, kn m (m + 4)) :: (3, kn m (m + 3)) :: adjE (.R 1 :: .Y :: .H :: .R (m + 4) ::
    replicate (m + 3) CpStep.Y) (2 :: kn m (m + 4) :: kn m (m + 3) :: kn m (m + 2) :: kd m (m + 1)) [kn m (m + 5)] = _
  congr 3
  have hs : 2 :: kn m (m + 4) :: kn m (m + 3) :: kn m (m + 2) :: kd m (m + 1) =
      (2 :: kn m (m + 4) :: kd1 m (m + 3)) ++ [kn m 0] := by
    rw [kd_split]; simp [kd1]
  show adjE (.Y :: .H :: .R (m + 4) :: replicate (m + 3) CpStep.Y)
    (rotrL 1 (2 :: kn m (m + 4) :: kn m (m + 3) :: kn m (m + 2) :: kd m (m + 1))) [kn m (m + 5)] = _
  rw [hs, frRotApp (n := 1) (by simp) (by simp)]
  show (2, kn m 0) :: (2, kn m (m + 4)) :: adjE (.H :: .R (m + 4) :: replicate (m + 3) CpStep.Y)
    (kn m 0 :: kn m (m + 4) :: kd1 m (m + 3)) [kn m (m + 5)] = _
  congr 2
  have h3 : kd1 m (m + 3) = kn m (m + 3) :: kd1 m (m + 2) := rfl
  rw [h3]
  show (kn m (m + 4), kn m 0) :: (kn m (m + 4), kn m (m + 5)) :: (kn m (m + 4), kn m (m + 3)) ::
    adjE (.R (m + 4) :: replicate (m + 3) CpStep.Y) (kn m 0 :: kn m (m + 5) :: kn m (m + 3) :: kd1 m (m + 2)) [] = _
  congr 3
  show adjE (replicate (m + 3) CpStep.Y) (rotrL (m + 4) ([kn m 0] ++ (kn m (m + 5) :: kn m (m + 3) :: kd1 m (m + 2)))) [] = _
  rw [frRotApp (n := m + 4) (by simp) (by simp)]
  rw [← adjE_ych]
  congr 1
  rw [kd_split]; simp [kd1]

theorem adjE_head (m : ℕ) (Q : CProg) :
    adjE ([.H, .R 2, .H, .R (2 * m + 7), .Y] ++ Q) (range (2 * m + 8)) (range' (kn m 0) (m + 6)) =
      frHeadE m ++ adjE Q (kd m 1 ++ range' 2 (2 * m + 5)) (range' (kn m 2) (m + 4)) := by
  have er : range (2 * m + 8) = 0 :: 1 :: (range' 2 (2 * m + 4) ++ [2 * m + 6, 2 * m + 7]) := by
    rw [range_eq_range', show 2 * m + 8 = 2 + ((2 * m + 4) + 2) by omega, ← range'_append, ← range'_append]
    simp [range'_succ]; omega
  have ek : range' (kn m 0) (m + 6) = kn m 0 :: kn m 1 :: range' (kn m 2) (m + 4) := by
    simp [range'_succ]
  rw [er, ek]
  have h2 : (range' 2 (2 * m + 4) ++ [2 * m + 6, 2 * m + 7]).headD 0 = 2 := by
    rw [show 2 * m + 4 = (2 * m + 3) + 1 by omega, range'_succ]; rfl
  show (1, 0) :: (1, kn m 0) :: (1, (range' 2 (2 * m + 4) ++ [2 * m + 6, 2 * m + 7]).headD 0) ::
    adjE (.R 2 :: .H :: .R (2 * m + 7) :: .Y :: Q) (0 :: kn m 0 :: (range' 2 (2 * m + 4) ++ [2 * m + 6, 2 * m + 7]))
      (kn m 1 :: range' (kn m 2) (m + 4)) = _
  rw [h2]
  simp only [frHeadE, cons_append, nil_append]
  congr 3
  show adjE (.H :: .R (2 * m + 7) :: .Y :: Q)
    (rotrL 2 ((0 :: kn m 0 :: range' 2 (2 * m + 4)) ++ [2 * m + 6, 2 * m + 7])) (kn m 1 :: range' (kn m 2) (m + 4)) = _
  rw [frRotApp (n := 2) (by simp) (by simp)]
  show (2 * m + 7, 2 * m + 6) :: (2 * m + 7, kn m 1) :: (2 * m + 7, 0) :: adjE (.R (2 * m + 7) :: .Y :: Q)
    ((2 * m + 6) :: kn m 1 :: 0 :: kn m 0 :: range' 2 (2 * m + 4)) (range' (kn m 2) (m + 4)) = _
  congr 3
  show adjE (.Y :: Q) (rotrL (2 * m + 7) ([2 * m + 6] ++ (kn m 1 :: 0 :: kn m 0 :: range' 2 (2 * m + 4))))
    (range' (kn m 2) (m + 4)) = _
  rw [frRotApp (n := 2 * m + 7) (by simp) (by simp)]
  show (0, kn m 1) :: (0, kn m 0) :: adjE Q (kn m 1 :: (kn m 0 :: range' 2 (2 * m + 4)) ++ [2 * m + 6])
    (range' (kn m 2) (m + 4)) = _
  congr 2
  have hr : range' 2 (2 * m + 5) = range' 2 (2 * m + 3) ++ [2 * m + 5, 2 * m + 6] := by
    rw [show 2 * m + 5 = (2 * m + 3 + 1) + 1 by omega, range'_concat, range'_concat]; simp; omega
  have hr' : range' 2 (2 * m + 4) = range' 2 (2 * m + 3) ++ [2 * m + 5] := by
    rw [show 2 * m + 4 = 2 * m + 3 + 1 by omega, range'_concat]; simp; omega
  rw [hr]; simp [kd, hr']

/-- **The edge fold of Franklin's wheel in closed form**, every hub degree `m + 5`. -/
theorem adjE_frN (m : ℕ) : adjE (frN m) (range (2 * m + 8)) (range' (kn m 0) (m + 6)) = frE m := by
  rw [frN, append_assoc, adjE_head]
  have := adjE_frBlocks m (frTail m) (m + 1) 0 (by omega)
  rw [show 2 * m + 5 - 2 * 0 = 2 * m + 5 by omega, show m + 4 - 0 = m + 4 by omega] at this
  rw [this, adjE_tail, frE, append_assoc]

/-! ### Contract-candidate edges (`ctrE`) in closed form -/

def frBlkC (m t : ℕ) : List (ℕ × ℕ) :=
  [(2 * m + 5 - 2 * t, kn m (t + 2)), (2 * m + 4 - 2 * t, kn m (t + 2)), (2 * m + 6 - 2 * t, kn m (t + 2)),
   (kn m (t + 2), kn m (t + 1))]

def frBlocksC (m : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | j, i + 1 => frBlkC m j ++ frBlocksC m (j + 1) i

def frYchC (m : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | 1 => []
  | j + 2 => (kn m (m + 5), kn m (j + 1)) :: frYchC m (j + 1)

def frHeadC (m : ℕ) : List (ℕ × ℕ) :=
  [(1, kn m 0), (0, kn m 0), (2, kn m 0), (2 * m + 7, kn m 1), (2 * m + 6, kn m 1), (0, kn m 1),
   (kn m 1, kn m 0)]

def frTailC (m : ℕ) : List (ℕ × ℕ) :=
  [(4, kn m (m + 3)), (3, kn m (m + 3)), (kn m (m + 2), kn m (m + 3)), (3, kn m (m + 4)), (2, kn m (m + 4)),
   (kn m (m + 3), kn m (m + 4)), (kn m 0, kn m (m + 4)), (kn m (m + 4), kn m (m + 5)), (kn m 0, kn m (m + 5)),
   (kn m (m + 3), kn m (m + 5))] ++ frYchC m (m + 3)

/-- **The contract-candidate edges of Franklin's wheel** (indices of a contract set point here). -/
def frC (m : ℕ) : List (ℕ × ℕ) := frHeadC m ++ frBlocksC m 0 (m + 1) ++ frTailC m

theorem ctrE_ych (m : ℕ) : ∀ j, ctrE (replicate (j + 1) CpStep.Y) (kn m (m + 5) :: kd m (j + 1)) [] =
    frYchC m (j + 1)
  | 0 => by simp [replicate, kd, ctrE, frYchC]
  | j + 1 => by
    obtain ⟨t, ht⟩ := kd_eq m j
    rw [replicate_succ]
    show ctrE (.Y :: .Y :: replicate j CpStep.Y) (kn m (m + 5) :: kn m (j + 2) :: kn m (j + 1) :: kd m j) [] = _
    show (kn m (m + 5), kn m (j + 1)) ::
      ctrE (.Y :: replicate j CpStep.Y) (kn m (m + 5) :: kn m (j + 1) :: kd m j) [] = _
    rw [← replicate_succ, show kn m (j + 1) :: kd m j = kd m (j + 1) from rfl, ctrE_ych m j]; rfl

theorem ctrE_blk (m j : ℕ) (hj : j ≤ m) (s : CpStep) (X : CProg) (K : List ℕ) :
    ctrE (frBlk m j ++ s :: X) (kd m (j + 1) ++ range' 2 (2 * m + 5 - 2 * j)) (kn m (j + 2) :: K) =
      frBlkC m j ++ ctrE (s :: X) (kd m (j + 2) ++ range' 2 (2 * m + 3 - 2 * j)) K := by
  have e1 : range' 2 (2 * m + 5 - 2 * j) =
      range' 2 (2 * m + 2 - 2 * j) ++ [2 * m + 4 - 2 * j, 2 * m + 5 - 2 * j, 2 * m + 6 - 2 * j] := by
    rw [show 2 * m + 5 - 2 * j = (2 * m + 2 - 2 * j) + 3 by omega, ← range'_append]
    simp [range'_succ]; omega
  rw [e1, ← append_assoc]
  simp only [frBlk, cons_append, nil_append]
  show ctrE (.H :: .R (2 * m + 6 - j) :: .Y :: s :: X)
    (rotrL 3 ((kd m (j + 1) ++ range' 2 (2 * m + 2 - 2 * j)) ++
      [2 * m + 4 - 2 * j, 2 * m + 5 - 2 * j, 2 * m + 6 - 2 * j])) (kn m (j + 2) :: K) = _
  rw [frRotApp (n := 3) (by simp) (by simp)]
  obtain ⟨t, ht⟩ := kd_eq m j
  show (2 * m + 5 - 2 * j, kn m (j + 2)) :: (2 * m + 4 - 2 * j, kn m (j + 2)) ::
    (2 * m + 6 - 2 * j, kn m (j + 2)) ::
    ctrE (.R (2 * m + 6 - j) :: .Y :: s :: X) ((2 * m + 4 - 2 * j) :: kn m (j + 2) :: (2 * m + 6 - 2 * j) ::
      (kd m (j + 1) ++ range' 2 (2 * m + 2 - 2 * j))) K = _
  simp only [frBlkC, cons_append, nil_append]
  congr 3
  show ctrE (.Y :: s :: X) (rotrL (2 * m + 6 - j) ([2 * m + 4 - 2 * j] ++ (kn m (j + 2) :: (2 * m + 6 - 2 * j) ::
      (kd m (j + 1) ++ range' 2 (2 * m + 2 - 2 * j))))) K = _
  rw [frRotApp (n := 2 * m + 6 - j) (P := [2 * m + 4 - 2 * j]) (by simp; omega) (by simp)]
  rw [show kd m (j + 1) = kn m (j + 1) :: kd m j from rfl, ht]
  show (kn m (j + 2), kn m (j + 1)) ::
    ctrE (s :: X) (kn m (j + 2) :: (kn m (j + 1) :: (kn m j :: t ++ range' 2 (2 * m + 2 - 2 * j)) ++
      [2 * m + 4 - 2 * j])) K = _
  congr 1
  rw [← ht]
  have e2 : range' 2 (2 * m + 3 - 2 * j) = range' 2 (2 * m + 2 - 2 * j) ++ [2 * m + 4 - 2 * j] := by
    rw [show 2 * m + 3 - 2 * j = (2 * m + 2 - 2 * j) + 1 by omega, range'_concat]
    simp; omega
  rw [e2]; simp [kd]

theorem frTail_cons (m : ℕ) : ∃ X, frTail m = .R 2 :: X := ⟨_, rfl⟩

theorem ctrE_frBlocks (m : ℕ) : ∀ i j, j + i = m + 1 →
    ctrE (frBlocks m j i ++ frTail m) (kd m (j + 1) ++ range' 2 (2 * m + 5 - 2 * j))
      (range' (kn m (j + 2)) (m + 4 - j)) =
      frBlocksC m j i ++ ctrE (frTail m) (kd m (m + 2) ++ range' 2 3) (range' (kn m (m + 3)) 3) := by
  intro i
  induction i with
  | zero =>
    intro j hj; obtain rfl : j = m + 1 := by omega
    simp only [frBlocks, frBlocksC, nil_append]
    rw [show 2 * m + 5 - 2 * (m + 1) = 3 by omega, show m + 4 - (m + 1) = 3 by omega]
  | succ i ih =>
    intro j hj
    obtain ⟨X, hX⟩ := frTail_cons m
    simp only [frBlocks, frBlocksC, append_assoc]
    have hne : ∃ s Y, frBlocks m (j + 1) i ++ frTail m = s :: Y := by
      cases i with
      | zero => exact ⟨.R 2, X, by simp [frBlocks, hX]⟩
      | succ i => exact ⟨.R 3, _, rfl⟩
    obtain ⟨s, Y, hY⟩ := hne
    rw [show m + 4 - j = (m + 3 - j) + 1 by omega, range'_succ, hY, ctrE_blk m j (by omega), ← hY]
    congr 1
    have := ih (j + 1) (by omega)
    rw [show 2 * m + 5 - 2 * (j + 1) = 2 * m + 3 - 2 * j by omega, show m + 4 - (j + 1) = m + 3 - j by omega,
      show kn m (j + 1 + 2) = kn m (j + 2) + 1 by unfold kn; omega] at this
    exact this

theorem ctrE_tail (m : ℕ) :
    ctrE (frTail m) (kd m (m + 2) ++ range' 2 3) (range' (kn m (m + 3)) 3) = frTailC m := by
  simp only [frTail, cons_append, nil_append]
  show ctrE (.H :: .R 1 :: .H :: .R 1 :: .Y :: .H :: .R (m + 4) :: replicate (m + 3) CpStep.Y)
    (rotrL 2 (kd m (m + 2) ++ [2, 3, 4])) (range' (kn m (m + 3)) 3) = _
  rw [show kd m (m + 2) ++ [2, 3, 4] = (kd m (m + 2) ++ [2]) ++ [3, 4] by simp, frRotApp (n := 2) (by simp) (by simp)]
  rw [show range' (kn m (m + 3)) 3 = [kn m (m + 3), kn m (m + 4), kn m (m + 5)] by simp [range'_succ, kn]; omega]
  have hk : kd m (m + 2) = kn m (m + 2) :: kd m (m + 1) := rfl
  rw [hk]
  show (4, kn m (m + 3)) :: (3, kn m (m + 3)) :: (kn m (m + 2), kn m (m + 3)) ::
    ctrE (.R 1 :: .H :: .R 1 :: .Y :: .H :: .R (m + 4) ::
    replicate (m + 3) CpStep.Y) (3 :: kn m (m + 3) :: (kn m (m + 2) :: kd m (m + 1) ++ [2]))
      [kn m (m + 4), kn m (m + 5)] = _
  simp only [frTailC, cons_append, nil_append]
  congr 3
  show ctrE (.H :: .R 1 :: .Y :: .H :: .R (m + 4) :: replicate (m + 3) CpStep.Y)
    (rotrL 1 ((3 :: kn m (m + 3) :: kn m (m + 2) :: kd m (m + 1)) ++ [2])) [kn m (m + 4), kn m (m + 5)] = _
  rw [frRotApp (n := 1) (by simp) (by simp)]
  show (3, kn m (m + 4)) :: (2, kn m (m + 4)) :: (kn m (m + 3), kn m (m + 4)) :: ctrE (.R 1 :: .Y :: .H ::
    .R (m + 4) :: replicate (m + 3) CpStep.Y) (2 :: kn m (m + 4) :: kn m (m + 3) :: kn m (m + 2) :: kd m (m + 1))
    [kn m (m + 5)] = _
  congr 3
  have hs : 2 :: kn m (m + 4) :: kn m (m + 3) :: kn m (m + 2) :: kd m (m + 1) =
      (2 :: kn m (m + 4) :: kd1 m (m + 3)) ++ [kn m 0] := by
    rw [kd_split]; simp [kd1]
  show ctrE (.Y :: .H :: .R (m + 4) :: replicate (m + 3) CpStep.Y)
    (rotrL 1 (2 :: kn m (m + 4) :: kn m (m + 3) :: kn m (m + 2) :: kd m (m + 1))) [kn m (m + 5)] = _
  rw [hs, frRotApp (n := 1) (by simp) (by simp)]
  show (kn m 0, kn m (m + 4)) :: ctrE (.H :: .R (m + 4) :: replicate (m + 3) CpStep.Y)
    (kn m 0 :: kn m (m + 4) :: kd1 m (m + 3)) [kn m (m + 5)] = _
  congr 1
  have h3 : kd1 m (m + 3) = kn m (m + 3) :: kd1 m (m + 2) := rfl
  rw [h3]
  show (kn m (m + 4), kn m (m + 5)) :: (kn m 0, kn m (m + 5)) :: (kn m (m + 3), kn m (m + 5)) ::
    ctrE (.R (m + 4) :: replicate (m + 3) CpStep.Y) (kn m 0 :: kn m (m + 5) :: kn m (m + 3) :: kd1 m (m + 2)) [] = _
  congr 3
  show ctrE (replicate (m + 3) CpStep.Y) (rotrL (m + 4) ([kn m 0] ++ (kn m (m + 5) :: kn m (m + 3) :: kd1 m (m + 2)))) [] = _
  rw [frRotApp (n := m + 4) (by simp) (by simp), ← ctrE_ych m (m + 2)]
  congr 1
  rw [kd_split]; simp [kd1]

theorem ctrE_head (m : ℕ) (s : CpStep) (Q : CProg) :
    ctrE ([.H, .R 2, .H, .R (2 * m + 7), .Y] ++ s :: Q) (range (2 * m + 8)) (range' (kn m 0) (m + 6)) =
      frHeadC m ++ ctrE (s :: Q) (kd m 1 ++ range' 2 (2 * m + 5)) (range' (kn m 2) (m + 4)) := by
  have er : range (2 * m + 8) = 0 :: 1 :: (range' 2 (2 * m + 4) ++ [2 * m + 6, 2 * m + 7]) := by
    rw [range_eq_range', show 2 * m + 8 = 2 + ((2 * m + 4) + 2) by omega, ← range'_append, ← range'_append]
    simp [range'_succ]; omega
  have ek : range' (kn m 0) (m + 6) = kn m 0 :: kn m 1 :: range' (kn m 2) (m + 4) := by
    simp [range'_succ]
  rw [er, ek]
  have h2 : (range' 2 (2 * m + 4) ++ [2 * m + 6, 2 * m + 7]).headD 0 = 2 := by
    rw [show 2 * m + 4 = (2 * m + 3) + 1 by omega, range'_succ]; rfl
  show (1, kn m 0) :: (0, kn m 0) :: ((range' 2 (2 * m + 4) ++ [2 * m + 6, 2 * m + 7]).headD 0, kn m 0) ::
    ctrE (.R 2 :: .H :: .R (2 * m + 7) :: .Y :: s :: Q) (0 :: kn m 0 :: (range' 2 (2 * m + 4) ++ [2 * m + 6, 2 * m + 7]))
      (kn m 1 :: range' (kn m 2) (m + 4)) = _
  rw [h2]
  simp only [frHeadC, cons_append, nil_append]
  congr 3
  show ctrE (.H :: .R (2 * m + 7) :: .Y :: s :: Q)
    (rotrL 2 ((0 :: kn m 0 :: range' 2 (2 * m + 4)) ++ [2 * m + 6, 2 * m + 7])) (kn m 1 :: range' (kn m 2) (m + 4)) = _
  rw [frRotApp (n := 2) (by simp) (by simp)]
  show (2 * m + 7, kn m 1) :: (2 * m + 6, kn m 1) :: (0, kn m 1) :: ctrE (.R (2 * m + 7) :: .Y :: s :: Q)
    ((2 * m + 6) :: kn m 1 :: 0 :: kn m 0 :: range' 2 (2 * m + 4)) (range' (kn m 2) (m + 4)) = _
  congr 3
  show ctrE (.Y :: s :: Q) (rotrL (2 * m + 7) ([2 * m + 6] ++ (kn m 1 :: 0 :: kn m 0 :: range' 2 (2 * m + 4))))
    (range' (kn m 2) (m + 4)) = _
  rw [frRotApp (n := 2 * m + 7) (by simp) (by simp)]
  show (kn m 1, kn m 0) :: ctrE (s :: Q) (kn m 1 :: (kn m 0 :: range' 2 (2 * m + 4)) ++ [2 * m + 6])
    (range' (kn m 2) (m + 4)) = _
  congr 1
  have hr : range' 2 (2 * m + 5) = range' 2 (2 * m + 3) ++ [2 * m + 5, 2 * m + 6] := by
    rw [show 2 * m + 5 = (2 * m + 3 + 1) + 1 by omega, range'_concat, range'_concat]; simp; omega
  have hr' : range' 2 (2 * m + 4) = range' 2 (2 * m + 3) ++ [2 * m + 5] := by
    rw [show 2 * m + 4 = 2 * m + 3 + 1 by omega, range'_concat]; simp; omega
  rw [hr]; simp [kd, hr']

/-- **The contract-candidate fold of Franklin's wheel in closed form**, every hub degree `m + 5`. -/
theorem ctrE_frN (m : ℕ) : ctrE (frN m) (range (2 * m + 8)) (range' (kn m 0) (m + 6)) = frC m := by
  have e : frN m = [.H, .R 2, .H, .R (2 * m + 7), .Y] ++ .R 3 :: (frBlocks m 0 (m + 1) ++ frTail m).tail := by
    simp [frN, frBlocks, frBlk]
  rw [e, ctrE_head]
  have := ctrE_frBlocks m (m + 1) 0 (by omega)
  rw [show 2 * m + 5 - 2 * 0 = 2 * m + 5 by omega, show m + 4 - 0 = m + 4 by omega] at this
  rw [show (CpStep.R 3 :: (frBlocks m 0 (m + 1) ++ frTail m).tail) = frBlocks m 0 (m + 1) ++ frTail m by
    simp [frBlocks, frBlk], this, ctrE_tail, frC, append_assoc]

end FourColor

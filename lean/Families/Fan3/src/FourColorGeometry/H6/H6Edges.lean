import FourColorGeometry.H6.H6Prog
import FourColorGeometry.Fan.CtrEdges

/-!
# The edges of H6(n) as named face pairs, every hub degree `j + 9`

Closed forms of the generic edge folds `adjE` (all edges) and `ctrE` (kernel edges in the port's
`ctrenum` order) on `h6Prog (j + 2)`.  Ring faces are named `0 .. j + 10` (`R = j + 11`), kernel
faces `k_t = R + t`, `t ≤ j + 8`: run fives `k_0 .. k_(j+1)`, then `k_(j+2)`, the hub `k_(j+3)`,
`k_(j+4)` and the four tail faces `k_(j+5) .. k_(j+8)`.

The program has two loops, so there are two generic lemmas: `adjE_hblocks` / `ctrE_hblocks` (blocks
`[H, R 1]`, each turning a ring face into a kernel face and bringing the last ring face to the
front) and `adjE_yrun` / `ctrE_yrun` (a run of `Y` steps round a fixed first face, the hub).
(Cross-checked by an independent Python script.)
-/

namespace FourColor

open _root_.List

theorem rotrL_app6 {P Q : List ℕ} {n : ℕ} (hn : n = Q.length) (hP : 0 < P.length) :
    rotrL n (P ++ Q) = Q ++ P := by
  subst hn
  rw [rotrL, Nat.mod_eq_of_lt (by simp; omega)]
  have : (P ++ Q).length - Q.length = P.length := by simp
  rw [this]
  exact rotate_append_length_eq P Q

/-! ### Blocks `[H, R 1]` -/

/-- All edges made by `i` blocks from the ring `a :: b :: (ks ++ range' s (L + i))`, new kernel
faces `kn, kn + 1, ..`. -/
def blkE : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _, _, _, _ => []
  | i + 1, a, b, ks, s, L, kn =>
      (b, a) :: (b, kn) :: (b, (ks ++ range' s (L + (i + 1))).headD a) ::
        blkE i (s + L + i) a (kn :: ks) s L (kn + 1)

/-- Kernel edges made by `i` blocks, in `ctrenum` order. -/
def blkC : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _, _, _, _ => []
  | i + 1, a, b, ks, s, L, kn =>
      (b, kn) :: (a, kn) :: ((ks ++ range' s (L + (i + 1))).headD a, kn) ::
        blkC i (s + L + i) a (kn :: ks) s L (kn + 1)

/-- The ring names after `i` blocks. -/
def blkR : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, a, b, ks, s, L, _ => a :: b :: (ks ++ range' s L)
  | i + 1, a, _, ks, s, L, kn => blkR i (s + L + i) a (kn :: ks) s L (kn + 1)

theorem blk_rot (a kn z : ℕ) (M : List ℕ) :
    rotrL 1 (a :: kn :: (M ++ [z])) = z :: a :: kn :: M := by
  have h := @rotrL_app6 (a :: kn :: M) [z] 1 (by simp) (by simp)
  simpa using h

theorem adjE_hblocks (j : ℕ) : ∀ i a b ks s L kn km,
    adjE (h6P i j) (a :: b :: (ks ++ range' s (L + i))) (range' kn i ++ km) =
      blkE i a b ks s L kn ++ adjE (h6Mid j) (blkR i a b ks s L kn) km := by
  intro i
  induction i with
  | zero => intro a b ks s L kn km; rfl
  | succ i ih =>
    intro a b ks s L kn km
    have e2 : range' kn (i + 1) ++ km = kn :: (range' (kn + 1) i ++ km) := by
      rw [range'_succ]; rfl
    have e3 : ks ++ range' s (L + (i + 1)) = (ks ++ range' s (L + i)) ++ [s + L + i] := by
      rw [show L + (i + 1) = (L + i) + 1 by omega, range'_concat, append_assoc]
      simp [Nat.add_assoc]
    rw [e2]
    show adjE (.H :: .R 1 :: h6P i j) (a :: b :: (ks ++ range' s (L + (i + 1)))) _ = _
    rw [adjE, adjE, e3, blk_rot]
    have := ih (s + L + i) a (kn :: ks) s L (kn + 1) km
    rw [cons_append] at this
    rw [this, blkE, blkR, e3]
    rfl

theorem ctrE_hblocks (j : ℕ) : ∀ i a b ks s L kn km,
    ctrE (h6P i j) (a :: b :: (ks ++ range' s (L + i))) (range' kn i ++ km) =
      blkC i a b ks s L kn ++ ctrE (h6Mid j) (blkR i a b ks s L kn) km := by
  intro i
  induction i with
  | zero => intro a b ks s L kn km; rfl
  | succ i ih =>
    intro a b ks s L kn km
    have e2 : range' kn (i + 1) ++ km = kn :: (range' (kn + 1) i ++ km) := by
      rw [range'_succ]; rfl
    have e3 : ks ++ range' s (L + (i + 1)) = (ks ++ range' s (L + i)) ++ [s + L + i] := by
      rw [show L + (i + 1) = (L + i) + 1 by omega, range'_concat, append_assoc]
      simp [Nat.add_assoc]
    rw [e2]
    show ctrE (.H :: .R 1 :: h6P i j) (a :: b :: (ks ++ range' s (L + (i + 1)))) _ = _
    rw [ctrE, ctrE, e3, blk_rot]
    have := ih (s + L + i) a (kn :: ks) s L (kn + 1) km
    rw [cons_append] at this
    rw [this, blkC, blkR, e3]
    rfl

/-- The ring after two or more blocks. -/
theorem blkR_eq : ∀ i a b ks s L kn,
    blkR (i + 2) a b ks s L kn =
      (s + L) :: (s + L + 1) :: ((range' kn (i + 2)).reverse ++ ks ++ range' s L) := by
  intro i
  induction i with
  | zero => intro a b ks s L kn; simp [blkR, range'_succ]
  | succ i ih =>
    intro a b ks s L kn
    rw [blkR, ih, show i + 1 + 2 = (i + 2) + 1 by omega, range'_succ (n := i + 2), reverse_cons]
    simp

/-! ### A run of `Y` steps round the first face -/

/-- Edges of `i` steps `Y` on the ring `h :: l`. -/
def yE (h : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | i + 1, x :: y :: l => (x, h) :: (x, y) :: yE h i (y :: l)
  | _, _ => []

/-- Kernel edges of `i` steps `Y` on the ring `h :: l`. -/
def yC (h : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | i + 1, _ :: y :: l => (h, y) :: yC h i (y :: l)
  | _, _ => []

theorem adjE_yrun (X : CProg) (h : ℕ) (k : List ℕ) : ∀ i (l : List ℕ), i + 1 ≤ l.length →
    adjE (replicate i .Y ++ X) (h :: l) k = yE h i l ++ adjE X (h :: l.drop i) k := by
  intro i
  induction i with
  | zero => intro l _; simp [yE]
  | succ i ih =>
    intro l hl
    match l, hl with
    | x :: y :: l, hl =>
      rw [replicate_succ, cons_append, adjE, ih (y :: l) (by simpa using hl), yE]
      rfl

theorem ctrE_yrun (s : CpStep) (X : CProg) (h : ℕ) (k : List ℕ) : ∀ i (l : List ℕ),
    i + 1 ≤ l.length →
    ctrE (replicate i .Y ++ s :: X) (h :: l) k = yC h i l ++ ctrE (s :: X) (h :: l.drop i) k := by
  intro i
  induction i with
  | zero => intro l _; simp [yC]
  | succ i ih =>
    intro l hl
    match l, hl with
    | x :: y :: l, hl =>
      have e : replicate (i + 1) CpStep.Y ++ s :: X = .Y :: (replicate i .Y ++ s :: X) := by
        rw [replicate_succ]; rfl
      obtain ⟨t, cp, hcp⟩ : ∃ t cp, replicate i CpStep.Y ++ s :: X = t :: cp := by
        cases i with
        | zero => exact ⟨s, X, rfl⟩
        | succ i => exact ⟨.Y, replicate i .Y ++ s :: X, by rw [replicate_succ]; rfl⟩
      rw [e, hcp, ctrE, ← hcp, ih (y :: l) (by simpa using hl), yC]
      rfl

/-! ### The tail -/

def h6TailE (h n4 n5 n6 n7 n8 n9 g q0 q1 q2 q3 : ℕ) : List (ℕ × ℕ) :=
  [(n4, h), (n4, q0), (n4, n5), (h, g), (h, q1), (h, q0), (g, n9), (g, q2), (g, q1), (q1, q2), (q1, q3), (q1, q0), (n5, q0), (n5, n6), (q0, q3), (q0, n6), (n6, q3), (n6, n7), (n7, q3), (n7, n8), (q3, q2), (q3, n8), (q2, n9), (q2, n8), (n9, n8)]

def h6TailC (h n4 n5 n6 n7 n8 n9 g q0 q1 q2 q3 : ℕ) : List (ℕ × ℕ) :=
  [(n4, q0), (h, q0), (n5, q0), (h, q1), (g, q1), (q0, q1), (g, q2), (n9, q2), (q1, q2), (q1, q3), (q2, q3), (q0, q3), (q0, n6), (q3, n6), (q3, n7), (q3, n8), (q2, n8)]

theorem adjE_h6Tail (h n4 n5 n6 n7 n8 n9 g q0 q1 q2 q3 : ℕ) :
    adjE h6Tail [h, n4, n5, n6, n7, n8, n9, g] [q0, q1, q2, q3] =
      h6TailE h n4 n5 n6 n7 n8 n9 g q0 q1 q2 q3 := rfl

theorem ctrE_h6Tail (h n4 n5 n6 n7 n8 n9 g q0 q1 q2 q3 : ℕ) :
    ctrE h6Tail [h, n4, n5, n6, n7, n8, n9, g] [q0, q1, q2, q3] =
      h6TailC h n4 n5 n6 n7 n8 n9 g q0 q1 q2 q3 := rfl

/-! ### Assembly: `h6Prog (j + 2)`, hub degree `j + 9` -/

/-- The ring after the blocks and the middle steps, behind the hub: the run fives still on the
ring, then the ring faces `2 .. 9`, then `k_(j+4)`. -/
def h6L (j : ℕ) : List ℕ :=
  (2 * j + 11) :: ((range' (j + 11) j).reverse ++ range' 2 7) ++ [9, 2 * j + 15]

/-- The nine edges of the middle steps. -/
def h6MidE (j : ℕ) : List (ℕ × ℕ) :=
  [(10, 9), (10, 2 * j + 13), (10, 2 * j + 12), (2 * j + 12, 2 * j + 13), (2 * j + 12, 2 * j + 14),
    (2 * j + 12, 2 * j + 11), (2 * j + 13, 9), (2 * j + 13, 2 * j + 15), (2 * j + 13, 2 * j + 14)]

def h6MidC (j : ℕ) : List (ℕ × ℕ) :=
  [(10, 2 * j + 13), (9, 2 * j + 13), (2 * j + 12, 2 * j + 13), (2 * j + 12, 2 * j + 14),
    (2 * j + 13, 2 * j + 14), (2 * j + 11, 2 * j + 14), (2 * j + 13, 2 * j + 15), (9, 2 * j + 15),
    (2 * j + 14, 2 * j + 15)]

/-- All edges of H6 with hub degree `j + 9`. -/
def h6E (j : ℕ) : List (ℕ × ℕ) :=
  blkE (j + 2) 0 1 [] 2 7 (j + 11) ++ (h6MidE j ++ (yE (2 * j + 14) (j + 3) (h6L j) ++
    h6TailE (2 * j + 14) 4 5 6 7 8 9 (2 * j + 15) (2 * j + 16) (2 * j + 17) (2 * j + 18) (2 * j + 19)))

/-- Kernel edges of H6 with hub degree `j + 9`, in `ctrenum` order. -/
def h6C (j : ℕ) : List (ℕ × ℕ) :=
  blkC (j + 2) 0 1 [] 2 7 (j + 11) ++ (h6MidC j ++ (yC (2 * j + 14) (j + 3) (h6L j) ++
    h6TailC (2 * j + 14) 4 5 6 7 8 9 (2 * j + 15) (2 * j + 16) (2 * j + 17) (2 * j + 18) (2 * j + 19)))

theorem h6_names (j : ℕ) :
    range (j + 11) = 0 :: 1 :: ([] ++ range' 2 (7 + (j + 2))) ∧
    range' (j + 11) (j + 9) = range' (j + 11) (j + 2) ++
      [2 * j + 13, 2 * j + 14, 2 * j + 15, 2 * j + 16, 2 * j + 17, 2 * j + 18, 2 * j + 19] := by
  constructor
  · rw [range_eq_range', show j + 11 = (7 + (j + 2)) + 1 + 1 by omega, range'_succ, range'_succ]
    rfl
  · rw [show j + 9 = (j + 2) + 7 by omega, range'_append_1 |>.symm]
    simp [range'_succ]; omega

theorem h6_ring0 (j : ℕ) : blkR (j + 2) 0 1 [] 2 7 (j + 11) =
    9 :: 10 :: (2 * j + 12) :: (2 * j + 11) :: ((range' (j + 11) j).reverse ++ range' 2 7) := by
  rw [blkR_eq, show j + 2 = j + 1 + 1 by omega, range'_concat, range'_concat]
  simp; omega

theorem h6_rotA (j c1 u v : ℕ) (W : List ℕ) (hW : W.length = j + 7) :
    rotrL (j + 2 + 8) (9 :: c1 :: u :: v :: W) = c1 :: u :: v :: (W ++ [9]) := by
  have h := @rotrL_app6 [9] (c1 :: u :: v :: W) (j + 2 + 8) (by simp [hW]) (by simp)
  simpa using h

theorem h6_rotB (c1 c2 v : ℕ) (W : List ℕ) :
    rotrL 1 (c1 :: c2 :: v :: (W ++ [9])) = 9 :: c1 :: c2 :: v :: W := by
  have h := @rotrL_app6 (c1 :: c2 :: v :: W) [9] 1 (by simp) (by simp)
  simpa using h

theorem h6_rotC (j c2 c3 v : ℕ) (W : List ℕ) (hW : W.length = j + 7) :
    rotrL (j + 2 + 7) (9 :: c3 :: c2 :: v :: W) = c2 :: (v :: W ++ [9, c3]) := by
  have h := @rotrL_app6 [9, c3] (c2 :: v :: W) (j + 2 + 7) (by simp [hW]) (by simp)
  simpa using h

theorem h6_drop (j : ℕ) : (h6L j).drop (j + 3) = [4, 5, 6, 7, 8, 9, 2 * j + 15] := by
  have e : h6L j = ((2 * j + 11) :: (range' (j + 11) j).reverse ++ [2, 3]) ++
      [4, 5, 6, 7, 8, 9, 2 * j + 15] := by
    simp [h6L, range'_succ]
  rw [e, drop_left' (by simp)]

/-- **All edges of H6(j + 9).** -/
theorem adjE_h6 (j : ℕ) :
    adjE (h6Prog (j + 2)) (range (j + 11)) (range' (j + 11) (j + 9)) = h6E j := by
  have hW : ((range' (j + 11) j).reverse ++ range' 2 7).length = j + 7 := by simp
  rw [(h6_names j).1, (h6_names j).2, h6Prog, adjE_hblocks, h6_ring0, h6E]
  congr 1
  rw [h6Mid]
  show adjE (.H :: .R (j + 2 + 8) :: .H :: .R 1 :: .H :: .R (j + 2 + 7) :: h6Y (j + 2)) _ _ = _
  rw [adjE, adjE, h6_rotA j _ _ _ _ hW, adjE, adjE, h6_rotB, adjE, adjE, h6_rotC j _ _ _ _ hW]
  have hY : h6Y (j + 2) = replicate (j + 3) .Y ++ h6Tail := rfl
  have hL : (2 * j + 11) :: ((range' (j + 11) j).reverse ++ range' 2 7) ++ [9, 2 * j + 15] = h6L j := rfl
  rw [hY, hL, adjE_yrun _ _ _ _ _ (by simp [h6L]), h6_drop, adjE_h6Tail]
  rfl

/-- **The kernel edges of H6(j + 9).** -/
theorem ctrE_h6 (j : ℕ) :
    ctrE (h6Prog (j + 2)) (range (j + 11)) (range' (j + 11) (j + 9)) = h6C j := by
  have hW : ((range' (j + 11) j).reverse ++ range' 2 7).length = j + 7 := by simp
  rw [(h6_names j).1, (h6_names j).2, h6Prog, ctrE_hblocks, h6_ring0, h6C]
  congr 1
  rw [h6Mid]
  show ctrE (.H :: .R (j + 2 + 8) :: .H :: .R 1 :: .H :: .R (j + 2 + 7) :: h6Y (j + 2)) _ _ = _
  rw [ctrE, ctrE, h6_rotA j _ _ _ _ hW, ctrE, ctrE, h6_rotB, ctrE, ctrE, h6_rotC j _ _ _ _ hW]
  have hY : h6Y (j + 2) = replicate (j + 3) .Y ++ .H :: h6Tail.tail := rfl
  have hL : (2 * j + 11) :: ((range' (j + 11) j).reverse ++ range' 2 7) ++ [9, 2 * j + 15] = h6L j := rfl
  rw [hY, hL, ctrE_yrun _ _ _ _ _ _ (by simp [h6L]), h6_drop]
  rfl

theorem cprsize_h6P (j : ℕ) : ∀ i, cprsize (h6P i j) = j + 9 := by
  intro i
  induction i with
  | zero =>
    have : ∀ m, cprsize (replicate m CpStep.Y ++ h6Tail) = m + 8 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [replicate_succ, cons_append, cprsize, ih]
    simp only [h6P, h6Mid, h6Y, cons_append, nil_append, cprsize, this]
  | succ i ih => simp only [h6P, cprsize, ih]

theorem cpksize_h6P (j : ℕ) : ∀ i, cpksize (h6P i j) = i + 7 := by
  intro i
  induction i with
  | zero =>
    have : ∀ m, cpksize (replicate m CpStep.Y ++ h6Tail) = 4 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => rw [replicate_succ, cons_append, cpksize, ih]
    simp only [h6P, h6Mid, h6Y, cons_append, nil_append, cpksize, this]
  | succ i ih => simp only [h6P, cpksize, ih]

theorem cprsize_h6 (j : ℕ) : cprsize (h6Prog j) = j + 9 := cprsize_h6P j j
theorem cpksize_h6 (j : ℕ) : cpksize (h6Prog j) = j + 7 := cpksize_h6P j j

end FourColor


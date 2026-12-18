import FourColorGeometry.F7.F7Prog
import FourColorGeometry.Fan.CtrEdges

/-!
# The edges of F7(n) as named face pairs, every n

Closed forms of the generic edge folds `adjE` (all edges) and `ctrE` (kernel edges in the
port's `ctrenum` order) on `f7Prog j`, with ring faces named `0 .. j + 10` and kernel faces
`j + 11 .. 2 j + 18`.  Names (R = j + 11): ring `r_i = i`; `f₁ = R`, `f₂ = R + 1`, hub `R + 2`,
`f_(3+t) = R + 3 + t` (t ≤ j), `g = R + j + 4`, `v1 = R + j + 5`, `S = R + j + 6`, `v4 = R + j + 7`.
-/

namespace FourColor

open _root_.List

theorem rotrL_app {P Q : List ℕ} {n : ℕ} (hn : n = Q.length) (hP : 0 < P.length) :
    rotrL n (P ++ Q) = Q ++ P := by
  subst hn
  rw [rotrL, Nat.mod_eq_of_lt (by simp; omega)]
  have : (P ++ Q).length - Q.length = P.length := by simp
  rw [this]
  exact rotate_append_length_eq P Q

/-- All edges of the tail. -/
def f7TailE (b0 s kn a z : ℕ) : List (ℕ × ℕ) :=
  [(s, b0), (s, kn), (s, s + 1), (b0, z), (b0, kn), (a, s + 7), (a, z), (kn, z), (kn, kn + 1), (kn, s + 1), (s + 1, kn + 1), (s + 1, kn + 2), (s + 1, s + 2), (kn + 1, z), (kn + 1, kn + 3), (kn + 1, kn + 2), (kn + 2, kn + 3), (kn + 2, kn + 4), (kn + 2, s + 2), (s + 2, kn + 4), (s + 2, s + 3), (s + 3, kn + 4), (s + 3, s + 4), (kn + 4, kn + 3), (kn + 4, s + 4), (s + 4, kn + 3), (s + 4, s + 5), (s + 5, kn + 3), (s + 5, s + 6), (kn + 3, z), (kn + 3, s + 6), (z, s + 7), (z, s + 6), (s + 7, s + 6)]

/-- Kernel edges of the tail, in `ctrenum` order. -/
def f7TailC (b0 s kn a z : ℕ) : List (ℕ × ℕ) :=
  [(s, kn), (b0, kn), (s + 1, kn), (z, kn), (s + 7, z), (kn, kn + 1), (z, kn + 1), (s + 1, kn + 1), (s + 1, kn + 2), (kn + 1, kn + 2), (s + 2, kn + 2), (kn + 1, kn + 3), (z, kn + 3), (kn + 2, kn + 3), (kn + 2, kn + 4), (kn + 3, kn + 4), (s + 2, kn + 4), (kn + 4, s + 3), (kn + 4, s + 4), (kn + 3, s + 4), (kn + 3, s + 5), (kn + 3, s + 6), (z, s + 6)]

theorem adjE_f7Tail (b0 s kn a z : ℕ) :
    adjE f7Tail (b0 :: (range' s 8 ++ [a, z])) (range' kn 5) = f7TailE b0 s kn a z := rfl

theorem ctrE_f7Tail (b0 s kn a z : ℕ) :
    ctrE f7Tail (b0 :: (range' s 8 ++ [a, z])) (range' kn 5) = f7TailC b0 s kn a z := rfl

/-- All edges of the tail with `i` blocks. -/
def f7BE : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, b0, s, kn, a, z => f7TailE b0 s kn a z
  | i + 1, b0, s, kn, a, z =>
      (s, b0) :: (s, kn) :: (s, s + 1) :: (b0, z) :: (b0, kn) :: f7BE i kn (s + 1) (kn + 1) a z

/-- Kernel edges of the tail with `i` blocks. -/
def f7BC : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, b0, s, kn, a, z => f7TailC b0 s kn a z
  | i + 1, b0, s, kn, a, z =>
      (s, kn) :: (b0, kn) :: (s + 1, kn) :: (z, kn) :: f7BC i kn (s + 1) (kn + 1) a z

theorem f7_block_names (i s kn a z : ℕ) :
    rotrL (i + 10) (z :: kn :: (range' (s + 1) (i + 8) ++ [a])) =
      kn :: (range' (s + 1) (i + 8) ++ [a, z]) := by
  have h := @rotrL_app [z] (kn :: (range' (s + 1) (i + 8) ++ [a])) (i + 10) (by simp) (by simp)
  simpa using h

theorem f7_block_names1 (i b0 s kn a z : ℕ) :
    rotrL 1 (b0 :: kn :: (range' (s + 1) (i + 8) ++ [a, z])) =
      z :: b0 :: kn :: (range' (s + 1) (i + 8) ++ [a]) := by
  have h := @rotrL_app (b0 :: kn :: (range' (s + 1) (i + 8) ++ [a])) [z] 1 (by simp) (by simp)
  simpa using h

theorem adjE_f7B : ∀ i b0 s kn a z : ℕ,
    adjE (f7B i) (b0 :: (range' s (i + 8) ++ [a, z])) (range' kn (i + 5)) = f7BE i b0 s kn a z := by
  intro i
  induction i with
  | zero => intro b0 s kn a z; exact adjE_f7Tail b0 s kn a z
  | succ i ih =>
    intro b0 s kn a z
    have e1 : range' s (i + 1 + 8) = s :: range' (s + 1) (i + 8) := by
      rw [show i + 1 + 8 = (i + 8) + 1 by omega, range'_succ]
    have e2 : range' kn (i + 1 + 5) = kn :: range' (kn + 1) (i + 5) := by
      rw [show i + 1 + 5 = (i + 5) + 1 by omega, range'_succ]
    have hd : (range' (s + 1) (i + 8) ++ [a, z]).headD b0 = s + 1 := by
      rw [show i + 8 = (i + 7) + 1 by omega, range'_succ]; rfl
    rw [e1, e2, f7B]
    show adjE (.H :: .R 1 :: .Y :: .R (i + 10) :: f7B i) (b0 :: s :: (range' (s + 1) (i + 8) ++ [a, z]))
      (kn :: range' (kn + 1) (i + 5)) = _
    rw [adjE, hd, adjE, f7_block_names1, adjE, adjE, f7_block_names, ih, f7BE]

theorem ctrE_f7B : ∀ i b0 s kn a z : ℕ,
    ctrE (f7B i) (b0 :: (range' s (i + 8) ++ [a, z])) (range' kn (i + 5)) = f7BC i b0 s kn a z := by
  intro i
  induction i with
  | zero => intro b0 s kn a z; exact ctrE_f7Tail b0 s kn a z
  | succ i ih =>
    intro b0 s kn a z
    have e1 : range' s (i + 1 + 8) = s :: range' (s + 1) (i + 8) := by
      rw [show i + 1 + 8 = (i + 8) + 1 by omega, range'_succ]
    have e2 : range' kn (i + 1 + 5) = kn :: range' (kn + 1) (i + 5) := by
      rw [show i + 1 + 5 = (i + 5) + 1 by omega, range'_succ]
    have hd : (range' (s + 1) (i + 8) ++ [a, z]).headD b0 = s + 1 := by
      rw [show i + 8 = (i + 7) + 1 by omega, range'_succ]; rfl
    obtain ⟨t, cp, hcp⟩ : ∃ t cp, f7B i = t :: cp := by
      cases h : f7B i with
      | nil => exact absurd h (f7B_ne_nil i)
      | cons t cp => exact ⟨t, cp, rfl⟩
    rw [e1, e2, f7B]
    show ctrE (.H :: .R 1 :: .Y :: .R (i + 10) :: f7B i) (b0 :: s :: (range' (s + 1) (i + 8) ++ [a, z]))
      (kn :: range' (kn + 1) (i + 5)) = _
    rw [ctrE, hd, ctrE, f7_block_names1, ctrE, ctrE, f7_block_names, ih, f7BC]

/-- All edges of F7 with hub degree `j + 8`. -/
def f7E (j : ℕ) : List (ℕ × ℕ) :=
  [(1, 0), (1, j + 11), (1, 2), (2, j + 11), (2, j + 12), (2, 3), (j + 11, 0), (j + 11, j + 13),
    (j + 11, j + 12)] ++ f7BE j (j + 12) 3 (j + 14) 0 (j + 13)

/-- Kernel edges of F7 with hub degree `j + 8`, in `ctrenum` order. -/
def f7C (j : ℕ) : List (ℕ × ℕ) :=
  [(1, j + 11), (0, j + 11), (2, j + 11), (2, j + 12), (j + 11, j + 12), (3, j + 12),
    (j + 11, j + 13), (0, j + 13), (j + 12, j + 13)] ++ f7BC j (j + 12) 3 (j + 14) 0 (j + 13)

theorem cprsize_f7B (j : ℕ) : cprsize (f7B j) = j + 11 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [f7B, cons_append, nil_append, cprsize, ih]

theorem cpksize_f7B (j : ℕ) : cpksize (f7B j) = j + 5 := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [f7B, cons_append, nil_append, cpksize, ih]

theorem cprsize_f7 (j : ℕ) : cprsize (f7Prog j) = j + 11 := by
  simp only [f7Prog, cons_append, nil_append, cprsize, cprsize_f7B]

theorem cpksize_f7 (j : ℕ) : cpksize (f7Prog j) = j + 8 := by
  simp only [f7Prog, cons_append, nil_append, cpksize, cpksize_f7B]

theorem f7_names (j : ℕ) :
    range (j + 11) = 0 :: 1 :: 2 :: range' 3 (j + 8) ∧
    range' (j + 11) (j + 8) = (j + 11) :: (j + 12) :: (j + 13) :: range' (j + 14) (j + 5) := by
  constructor
  · rw [range_eq_range', show j + 11 = (j + 8) + 1 + 1 + 1 by omega, range'_succ, range'_succ,
      range'_succ]
  · rw [show j + 8 = (j + 5) + 1 + 1 + 1 by omega, range'_succ, range'_succ, range'_succ]

theorem f7_pre1 (j : ℕ) : rotrL (j + 10) (0 :: (j + 11) :: 2 :: range' 3 (j + 8)) =
    (j + 11) :: 2 :: (range' 3 (j + 8) ++ [0]) := by
  have h := @rotrL_app [0] ((j + 11) :: 2 :: range' 3 (j + 8)) (j + 10) (by simp) (by simp)
  simpa using h

theorem f7_pre2 (j : ℕ) : rotrL 1 ((j + 11) :: (j + 12) :: (range' 3 (j + 8) ++ [0])) =
    0 :: (j + 11) :: (j + 12) :: range' 3 (j + 8) := by
  have h := @rotrL_app ((j + 11) :: (j + 12) :: range' 3 (j + 8)) [0] 1 (by simp) (by simp)
  simpa using h

theorem f7_pre3 (j : ℕ) : rotrL (j + 9) (0 :: (j + 13) :: (j + 12) :: range' 3 (j + 8)) =
    (j + 12) :: (range' 3 (j + 8) ++ [0, j + 13]) := by
  have h := @rotrL_app [0, j + 13] ((j + 12) :: range' 3 (j + 8)) (j + 9) (by simp) (by simp)
  simpa using h

theorem f7_hd3 (j : ℕ) (x : ℕ) : (range' 3 (j + 8) ++ [0]).headD x = 3 := by
  rw [show j + 8 = (j + 7) + 1 by omega, range'_succ]; rfl

/-- **All edges of F7(j + 8).** -/
theorem adjE_f7 (j : ℕ) :
    adjE (f7Prog j) (range (j + 11)) (range' (j + 11) (j + 8)) = f7E j := by
  rw [(f7_names j).1, (f7_names j).2, f7Prog]
  show adjE (.H :: .R (j + 10) :: .H :: .R 1 :: .H :: .R (j + 9) :: f7B j) _ _ = _
  rw [adjE, adjE, f7_pre1, adjE, f7_hd3, adjE, f7_pre2, adjE, adjE, f7_pre3, adjE_f7B]
  rfl

/-- **The kernel edges of F7(j + 8).** -/
theorem ctrE_f7 (j : ℕ) :
    ctrE (f7Prog j) (range (j + 11)) (range' (j + 11) (j + 8)) = f7C j := by
  rw [(f7_names j).1, (f7_names j).2, f7Prog]
  show ctrE (.H :: .R (j + 10) :: .H :: .R 1 :: .H :: .R (j + 9) :: f7B j) _ _ = _
  rw [ctrE, ctrE, f7_pre1, ctrE, f7_hd3, ctrE, f7_pre2, ctrE, ctrE, f7_pre3, ctrE_f7B]
  rfl

end FourColor

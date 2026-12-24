module

public import Fam.Reducible

@[expose] public section

/-!
# A run of pentagons of any length beside a fixed end piece

A member of a family is a hub with `n + 1` pentagons `p 0, …, p n` in a row round it, and a fixed `Piece` that closes the gap.
The configuration is written down as its triangles (one for each cubic node). The piece holds a fixed list of triangles; the run
adds three triangles for each `t < n`:

  `(hub, p t, p (t+1))`,  `(p (t+1), p t, r (t+1))`,  `(p (t+1), r (t+1), r (t+2))`,

where `r 1, …, r (n+1)` are the ring faces along the run. A dart is a corner of a triangle, and its edge is the side that comes
from the corner before it. The faces of the piece go by codes that do not depend on `n`:

* `2, …, l + 4` ring faces of the piece in ring order, `l + 4` next to `p 0`;
* `1` and `l + 5`: the ring faces `r (n+1)` and `r 1`;
* `l + 6` and `l + 8`: the pentagons `p n` and `p 0`; `l + 9`: the hub; `l + 10, …, l + 10 + t`: the other inner faces.

`ok` checks a piece once. `Piece.valid` and `Piece.conn` then hold for every `n ≥ 1`.
-/

namespace Fam

open FCT.Dred (Conf get_map_range)
open FCT

structure Piece where
  /-- `1` if the ring vector starts at the face `l + 4`, one place before the run -/
  a : ℕ
  l : ℕ
  t : ℕ
  /-- the corners of the triangles, three by three -/
  fB : List ℕ
  /-- the other dart of each edge; `B + 1, B + 5` and `B + 9, B + 15` stand for the first and the last unit of the run -/
  eB : List ℕ
  /-- the darts that meet the run: on the hub, `p 0`, `p n` and `r (n+1)` -/
  a1 : ℕ
  a5 : ℕ
  a0 : ℕ
  a6 : ℕ
  /-- the boundary darts of the faces `0, …, l + 5` (the first two are not used) -/
  rB : List ℕ
deriving DecidableEq

namespace Piece

variable (P : Piece)

def B : ℕ := P.fB.length
def f0 (y : ℕ) : ℕ := P.fB.getD y 0
def e0 (y : ℕ) : ℕ := P.eB.getD y 0
def r0 (c : ℕ) : ℕ := P.rB.getD c 0

/-- number of ring faces -/
def k (n : ℕ) : ℕ := n + P.l + 4

/-- label of `p 0` -/
def p0 (n : ℕ) : ℕ := n + P.l + 6 + P.t

/-- the label of a code: ring faces first, in ring order from `r 1` (or from the face before it), then the piece, then the run -/
def lab (n c : ℕ) : ℕ :=
  if c = 1 then P.a + n
  else if c ≤ P.l + 4 then (if P.a = 1 ∧ c = P.l + 4 then 0 else P.a + n + c - 1)
  else if c = P.l + 5 then P.a
  else if c = P.l + 6 then P.p0 n + n
  else if c = P.l + 8 then P.p0 n
  else P.k n + c - (P.l + 9)

def nS (y : ℕ) : ℕ := if y % 3 = 2 then y - 2 else y + 1
def niS (y : ℕ) : ℕ := if y % 3 = 0 then y + 2 else y - 1

/-- corner `j` of the three triangles that the step from `p t` to `p (t+1)` adds -/
def u (t j : ℕ) : ℕ := P.B + 9 * t + j

def unitE (n t : ℕ) : ℕ → ℕ
  | 0 => if t + 1 = n then P.a0 else P.u (t + 1) 1
  | 1 => if t = 0 then P.a1 else P.u (t - 1) 0
  | 2 => P.u t 4
  | 3 => P.u t 7
  | 4 => P.u t 2
  | 5 => if t = 0 then P.a5 else P.u (t - 1) 6
  | 6 => if t + 1 = n then P.a6 else P.u (t + 1) 5
  | 7 => P.u t 3
  | j => P.u t j

def unitF (n t : ℕ) : ℕ → ℕ
  | 0 => P.k n
  | 1 | 4 => P.p0 n + t
  | 2 | 3 | 6 => P.p0 n + t + 1
  | 8 => P.a + t + 1
  | _ => P.a + t

/-- a code of the piece's edge table, in the member `n` -/
def dec (n c : ℕ) : ℕ := if c < P.B + 9 then c else c + 9 * n - 18

def eS (n y : ℕ) : ℕ := if y < P.B then P.dec n (P.e0 y) else P.unitE n ((y - P.B) / 9) ((y - P.B) % 9)
def fS (n y : ℕ) : ℕ := if y < P.B then P.lab n (P.f0 y) else P.unitF n ((y - P.B) / 9) ((y - P.B) % 9)

def rS (n i : ℕ) : ℕ :=
  if i < P.a then P.r0 (P.l + 4) else if i = P.a then P.r0 (P.l + 5) else if i ≤ P.a + n then P.u (i - P.a - 1) 8
  else P.r0 (i + 1 - P.a - n)

/-- **The member with `n + 1` run pentagons.** -/
def conf (n : ℕ) : Conf where
  m := P.B + 9 * n
  nL := (List.range (P.B + 9 * n)).map nS
  niL := (List.range (P.B + 9 * n)).map niS
  eL := (List.range (P.B + 9 * n)).map (P.eS n)
  faceL := (List.range (P.B + 9 * n)).map (P.fS n)
  ringL := (List.range (P.k n)).map (P.rS n)
  nF := P.p0 n + n + 1

/-! ### The checks on a piece -/

/-- follow a face inside the piece until it ends or leaves the piece -/
def go : ℕ → ℕ → ℕ
  | 0, z => z
  | f + 1, z => if P.e0 z < P.B ∧ P.e0 z ≠ z then go f (niS (P.e0 z)) else z

/-- `r` is met on the way round the face of `y` inside the piece -/
def hits (r : ℕ) : ℕ → ℕ → Bool
  | 0, y => decide (y = r)
  | f + 1, y => decide (y = r) || (decide (P.e0 y < P.B ∧ P.e0 y ≠ y) && hits r f (niS (P.e0 y)))

/-- a dart of the piece on each face -/
def rt (c : ℕ) : ℕ :=
  if c = P.l + 9 then P.a1 else if c = P.l + 8 then P.a5 else if c = P.l + 6 then P.a0 else if c = 1 then P.a6
  else if c ≤ P.l + 5 then P.r0 c else P.fB.idxOf c

def okD (y : ℕ) : Bool :=
  let c := P.e0 y
  decide (1 ≤ P.f0 y ∧ P.f0 y ≤ P.l + 10 + P.t ∧ P.f0 y ≠ P.l + 7) && P.hits (P.rt (P.f0 y)) P.B y &&
  (if c < P.B then decide (P.e0 c = y ∧ ((c = y ∧ P.f0 y ≠ 1 ∧ P.f0 y ≤ P.l + 5 ∧ P.r0 (P.f0 y) = y) ∨ (c ≠ y ∧ P.f0 (niS c) = P.f0 y)))
   else decide ((c = P.B + 1 ∧ y = P.a1 ∧ P.f0 y = P.l + 9) ∨ (c = P.B + 5 ∧ y = P.a5 ∧ P.f0 y = P.l + 8) ∨
    (c = P.B + 9 ∧ y = P.a0 ∧ P.f0 y = P.l + 6) ∨ (c = P.B + 15 ∧ y = P.a6 ∧ P.f0 y = 1)))

def ok : Bool :=
  decide (P.a ≤ 1 ∧ P.B % 3 = 0 ∧ P.a1 < P.B ∧ P.a5 < P.B ∧ P.a0 < P.B ∧ P.a6 < P.B ∧ P.e0 P.a1 = P.B + 1 ∧ P.e0 P.a5 = P.B + 5 ∧
    P.e0 P.a0 = P.B + 9 ∧ P.e0 P.a6 = P.B + 15 ∧ niS P.a5 = P.r0 (P.l + 5) ∧ P.go P.B (niS (P.r0 2)) = P.a6 ∧
    P.f0 (niS P.a0) = P.l + 9 ∧ P.f0 (niS P.a1) = P.l + 8 ∧ P.f0 (niS P.a6) = P.l + 6) &&
  (List.range P.B).all P.okD &&
  (List.range (P.l + 4)).all (fun c => decide (P.r0 (c + 2) < P.B ∧ P.e0 (P.r0 (c + 2)) = P.r0 (c + 2) ∧ P.f0 (P.r0 (c + 2)) = c + 2)) &&
  (List.range (P.l + 3)).all (fun c => decide (P.go P.B (niS (P.r0 (c + 3))) = P.r0 (c + 2)))

/-- what `ok` says -/
structure Ok : Prop where
  a_le : P.a ≤ 1
  B3 : P.B % 3 = 0
  a1_lt : P.a1 < P.B
  a5_lt : P.a5 < P.B
  a0_lt : P.a0 < P.B
  a6_lt : P.a6 < P.B
  e_a1 : P.e0 P.a1 = P.B + 1
  e_a5 : P.e0 P.a5 = P.B + 5
  e_a0 : P.e0 P.a0 = P.B + 9
  e_a6 : P.e0 P.a6 = P.B + 15
  r1 : niS P.a5 = P.r0 (P.l + 5)
  go2 : P.go P.B (niS (P.r0 2)) = P.a6
  n0 : P.f0 (niS P.a0) = P.l + 9
  n1 : P.f0 (niS P.a1) = P.l + 8
  n6 : P.f0 (niS P.a6) = P.l + 6
  code : ∀ y < P.B, 1 ≤ P.f0 y ∧ P.f0 y ≤ P.l + 10 + P.t ∧ P.f0 y ≠ P.l + 7
  hit : ∀ y < P.B, P.hits (P.rt (P.f0 y)) P.B y = true
  edge : ∀ y < P.B, (P.e0 y < P.B ∧ P.e0 (P.e0 y) = y ∧
      ((P.e0 y = y ∧ P.f0 y ≠ 1 ∧ P.f0 y ≤ P.l + 5 ∧ P.r0 (P.f0 y) = y) ∨ (P.e0 y ≠ y ∧ P.f0 (niS (P.e0 y)) = P.f0 y))) ∨
    ((P.e0 y = P.B + 1 ∧ y = P.a1 ∧ P.f0 y = P.l + 9) ∨ (P.e0 y = P.B + 5 ∧ y = P.a5 ∧ P.f0 y = P.l + 8) ∨
    (P.e0 y = P.B + 9 ∧ y = P.a0 ∧ P.f0 y = P.l + 6) ∨ (P.e0 y = P.B + 15 ∧ y = P.a6 ∧ P.f0 y = 1))
  ring : ∀ c, 2 ≤ c → c ≤ P.l + 5 → P.r0 c < P.B ∧ P.e0 (P.r0 c) = P.r0 c ∧ P.f0 (P.r0 c) = c
  goc : ∀ c, 2 ≤ c → c ≤ P.l + 4 → P.go P.B (niS (P.r0 (c + 1))) = P.r0 c

variable {P}

theorem ok_of (h : P.ok = true) : P.Ok := by
  simp only [ok, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, hD⟩, hr⟩, hg⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_, fun c h h' => ?_, fun c h h' => ?_⟩
  · have := hD y hy; simp only [okD, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.1
  · have := hD y hy; simp only [okD, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1.2
  · have := hD y hy
    simp only [okD, Bool.and_eq_true] at this
    have := this.2
    split_ifs at this with hc
    · exact .inl ⟨hc, of_decide_eq_true this⟩
    · exact .inr (of_decide_eq_true this)
  · have := hr (c - 2) (by omega); rwa [show c - 2 + 2 = c by omega] at this
  · have := hg (c - 2) (by omega); rwa [show c - 2 + 2 = c by omega, show c - 2 + 3 = c + 1 by omega] at this

/-! ### Reading the configuration -/

section
variable (n : ℕ)

theorem eS_u {t j : ℕ} (h : j < 9) : P.eS n (P.u t j) = P.unitE n t j := by
  unfold eS u
  rw [ite_eq_right (by omega), show (P.B + 9 * t + j - P.B) / 9 = t by omega, show (P.B + 9 * t + j - P.B) % 9 = j by omega]

theorem fS_u {t j : ℕ} (h : j < 9) : P.fS n (P.u t j) = P.unitF n t j := by
  unfold fS u
  rw [ite_eq_right (by omega), show (P.B + 9 * t + j - P.B) / 9 = t by omega, show (P.B + 9 * t + j - P.B) % 9 = j by omega]

theorem eS_b {y : ℕ} (h : y < P.B) : P.eS n y = P.dec n (P.e0 y) := ite_eq_left h
theorem fS_b {y : ℕ} (h : y < P.B) : P.fS n y = P.lab n (P.f0 y) := ite_eq_left h

theorem cases_dart {y : ℕ} (h : y < P.B + 9 * n) : y < P.B ∨ ∃ t < n, ∃ j < 9, y = P.u t j := by
  by_cases hb : y < P.B
  · exact .inl hb
  · exact .inr ⟨(y - P.B) / 9, by omega, (y - P.B) % 9, by omega, by unfold u; omega⟩

theorem niS_lt {y b : ℕ} (hb : b % 3 = 0) (h : y < b) : niS y < b := by unfold niS; split_ifs <;> omega

theorem niS_u (hP : P.Ok) (t j : ℕ) : niS (P.u t j) = P.u t (niS j) := by
  have := hP.B3
  unfold niS u; split_ifs <;> omega

theorem nS_u (hP : P.Ok) (t j : ℕ) : nS (P.u t j) = P.u t (nS j) := by
  have := hP.B3
  unfold nS u; split_ifs <;> omega

@[simp] theorem conf_m : (P.conf n).m = P.B + 9 * n := rfl
@[simp] theorem conf_k : (P.conf n).k = P.k n := by simp [Conf.k, conf]
@[simp] theorem conf_nF : (P.conf n).nF = P.p0 n + n + 1 := rfl

variable {n}
theorem nC_eq {y : ℕ} (h : y < P.B + 9 * n) : (P.conf n).nC y = nS y := get_map_range _ h
theorem ni_eq {y : ℕ} (h : y < P.B + 9 * n) : (P.conf n).ni y = niS y := get_map_range _ h
theorem eC_eq {y : ℕ} (h : y < P.B + 9 * n) : (P.conf n).eC y = P.eS n y := get_map_range _ h
theorem face_eq {y : ℕ} (h : y < P.B + 9 * n) : (P.conf n).face y = P.fS n y := get_map_range _ h
theorem ring_eq {i : ℕ} (h : i < P.k n) : (P.conf n).ring i = P.rS n i := get_map_range _ h

end

/-- codes in use -/
def Code (P : Piece) (c : ℕ) : Prop := 1 ≤ c ∧ c ≤ P.l + 10 + P.t ∧ c ≠ P.l + 7

theorem lab_inj {n c d : ℕ} (ha : P.a ≤ 1) (hn : 1 ≤ n) (hc : P.Code c) (hd : P.Code d) (h : P.lab n c = P.lab n d) : c = d := by
  unfold Code at hc hd; unfold lab p0 k at h; split_ifs at h <;> omega

theorem lab_lt {n c : ℕ} (ha : P.a ≤ 1) (hc : P.Code c) : P.lab n c < P.p0 n + n + 1 := by
  unfold Code at hc; unfold lab p0 k; split_ifs <;> omega

end Piece

end Fam

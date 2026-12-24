module

public import Fam.Reducible
public import Fam.StripSpec

@[expose] public section

/-!
# A hub and its neighbors as a configuration

The hub has `n` sides. Its neighbors `S 0, …, S (n-1)` have any sizes from 5 on. Round them lie `r` ring faces, and `S i` touches the ring
faces `st i, …, st (i+1)`, so it has `st (i+1) - st i + 4` sides. The configuration is written down as its triangles, one for each cubic node:

* `h i`: the hub, `S i`, `S (i+1)`;
* `c i`: `S (i+1)`, `S i` and the ring face `st (i+1)` that both touch;
* `p q`: the ring faces `q` and `q+1`, and the neighbor `ow q` that touches both.

A dart is a corner of a triangle, and its edge is the side that comes from the corner before it.
-/

namespace Wheels

open FCT.Dred (Conf get_map_range)
open FCT.Dred.Conf
open Fam.Piece (nS niS)

structure Wheel where
  n : ℕ
  r : ℕ
  st : ℕ → ℕ
  ow : ℕ → ℕ

inductive Dart
  | h (i s : ℕ)
  | c (i s : ℕ)
  | p (q s : ℕ)

namespace Wheel

variable (W : Wheel)

structure Ok : Prop where
  n3 : 3 ≤ W.n
  st0 : W.st 0 = 0
  stn : W.st W.n = W.r
  lt : ∀ i < W.n, W.st i < W.st (i + 1)
  ow : ∀ q < W.r, W.ow q < W.n ∧ W.st (W.ow q) ≤ q ∧ q < W.st (W.ow q + 1)

/-- the next neighbor, and the one before -/
def sc (i : ℕ) : ℕ := if i + 1 = W.n then 0 else i + 1
def pr (i : ℕ) : ℕ := if i = 0 then W.n - 1 else i - 1
/-- a ring place, with `r` read as `0` -/
def wr (q : ℕ) : ℕ := if q = W.r then 0 else q

/-- the other dart of the edge -/
def E : Dart → Dart
  | .h i 0 => .h (W.sc i) 1
  | .h i 1 => .h (W.pr i) 0
  | .h i _ => .c i 1
  | .c i 0 => .p (W.wr (W.st (i + 1))) 1
  | .c i 1 => .h i 2
  | .c i _ => .p (W.st (i + 1) - 1) 0
  | .p q 0 => if W.st (W.ow q + 1) = q + 1 then .c (W.ow q) 2 else .p (q + 1) 1
  | .p q 1 => if W.st (W.ow q) = q then .c (W.pr (W.ow q)) 0 else .p (q - 1) 0
  | .p q s => .p q s

/-- the face: ring faces `0, …, r-1`, neighbors `r, …, r+n-1`, hub `r+n` -/
def F : Dart → ℕ
  | .h _ 0 => W.r + W.n
  | .h i 1 => W.r + i
  | .h i _ => W.r + W.sc i
  | .c i 0 => W.r + W.sc i
  | .c i 1 => W.r + i
  | .c i _ => W.wr (W.st (i + 1))
  | .p q 0 => W.r + W.ow q
  | .p q 1 => q
  | .p q _ => W.wr (q + 1)

/-- the darts of the wheel -/
def In : Dart → Prop
  | .h i s => i < W.n ∧ s < 3
  | .c i s => i < W.n ∧ s < 3
  | .p q s => q < W.r ∧ s < 3

/-- the corner before -/
def pre : Dart → Dart
  | .h i s => .h i (niS s)
  | .c i s => .c i (niS s)
  | .p q s => .p q (niS s)

def num : Dart → ℕ
  | .h i s => 3 * i + s
  | .c i s => 3 * (W.n + i) + s
  | .p q s => 3 * (2 * W.n + q) + s

def dart (y : ℕ) : Dart :=
  if y / 3 < W.n then .h (y / 3) (y % 3) else if y / 3 < 2 * W.n then .c (y / 3 - W.n) (y % 3) else .p (y / 3 - 2 * W.n) (y % 3)

def m : ℕ := 3 * (2 * W.n + W.r)

/-- **The hub with its neighbors.** -/
def conf : Conf where
  m := W.m
  nL := (List.range W.m).map nS
  niL := (List.range W.m).map niS
  eL := (List.range W.m).map fun y => W.num (W.E (W.dart y))
  faceL := (List.range W.m).map fun y => W.F (W.dart y)
  ringL := (List.range W.r).map fun i => W.num (.p (if i = 0 then W.r - 1 else i - 1) 2)
  nF := W.r + W.n + 1

variable {W}

theorem num_dart (y : ℕ) : W.num (W.dart y) = y := by
  unfold dart; split_ifs <;> simp only [num] <;> omega

theorem dart_at (k s : ℕ) (hs : s < 3) : W.dart (3 * k + s) =
    if k < W.n then .h k s else if k < 2 * W.n then .c (k - W.n) s else .p (k - 2 * W.n) s := by
  have h1 : (3 * k + s) / 3 = k := by omega
  have h2 : (3 * k + s) % 3 = s := by omega
  unfold dart; simp only [h1, h2]

theorem dart_num {d : Dart} (h : W.In d) : W.dart (W.num d) = d := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := h <;> simp only [num] <;> rw [dart_at _ _ h2]
  · rw [ite_eq_left h1]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem in_dart {y : ℕ} (h : y < W.m) : W.In (W.dart y) := by
  unfold m at h; unfold dart; split_ifs <;> simp only [In] <;> omega

theorem num_lt {d : Dart} (h : W.In d) : W.num d < W.m := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := h <;> simp only [num, m] <;> omega

theorem num_inj {d e : Dart} (hd : W.In d) (he : W.In e) (h : W.num d = W.num e) : d = e := by
  rw [← dart_num hd, h, dart_num he]

theorem niS_add (k : ℕ) {s : ℕ} (hs : s < 3) : niS (3 * k + s) = 3 * k + niS s := by
  unfold niS; split_ifs <;> omega

theorem num_pre {d : Dart} (h : W.In d) : W.num (pre d) = niS (W.num d) := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := h <;> simp only [num, pre] <;> rw [niS_add _ h2]

theorem in_pre {d : Dart} (h : W.In d) : W.In (pre d) := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := h <;> simp only [In, pre, niS] <;> split_ifs <;> omega

section
variable (h : W.Ok)
include h

theorem mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ W.n) : W.st i ≤ W.st j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.lt j (by omega)).le

theorem ow_eq {i q : ℕ} (hi : i < W.n) (h1 : W.st i ≤ q) (h2 : q < W.st (i + 1)) : W.ow q = i := by
  have hr : q < W.r := h2.trans_le (h.stn ▸ mono h (by omega) le_rfl)
  obtain ⟨a, b, c⟩ := h.ow q hr
  rcases Nat.lt_trichotomy (W.ow q) i with e | e | e
  · have := mono h (show W.ow q + 1 ≤ i by omega) (by omega); omega
  · exact e
  · have := mono h (show i + 1 ≤ W.ow q by omega) (by omega); omega

theorem st_le {i : ℕ} (hi : i ≤ W.n) : W.st i ≤ W.r := h.stn ▸ mono h hi le_rfl

/-- the last place of `S i` -/
theorem ow_last {i : ℕ} (hi : i < W.n) : W.ow (W.st (i + 1) - 1) = i := by
  have := h.lt i hi; exact ow_eq h hi (by omega) (by omega)

theorem ow_st {i : ℕ} (hi : i < W.n) : W.ow (W.st i) = i := ow_eq h hi le_rfl (h.lt i hi)

theorem sc_lt {i : ℕ} (hi : i < W.n) : W.sc i < W.n := by unfold sc; split_ifs <;> omega
theorem pr_lt {i : ℕ} (hi : i < W.n) : W.pr i < W.n := by unfold pr; split_ifs <;> omega
theorem sc_pr {i : ℕ} (hi : i < W.n) : W.sc (W.pr i) = i := by unfold sc pr; have := h.n3; (repeat' split) <;> omega
theorem pr_sc {i : ℕ} (_ : i < W.n) : W.pr (W.sc i) = i := by unfold sc pr; have := h.n3; (repeat' split) <;> omega

theorem r3 : 3 ≤ W.r := by
  have h0 := h.lt 0 (by have := h.n3; omega); have h1 := h.lt 1 (by have := h.n3; omega); have h2 := h.lt 2 (by have := h.n3; omega)
  have := st_le h h.n3; norm_num at h0 h1 h2; omega

/-- where `S (i+1)` begins -/
theorem wr_st {i : ℕ} (hi : i < W.n) : W.wr (W.st (i + 1)) = W.st (W.sc i) := by
  unfold wr sc
  by_cases e : i + 1 = W.n
  · rw [ite_eq_left (by rw [e, h.stn]), ite_eq_left e, h.st0]
  · have := h.lt (i + 1) (by omega); have := st_le h (show i + 1 + 1 ≤ W.n by omega)
    rw [ite_eq_right (by omega), ite_eq_right e]

theorem wr_lt {q : ℕ} (hq : q < W.r) : W.wr (q + 1) < W.r := by unfold wr; split_ifs <;> omega

theorem back_wr {q : ℕ} (_ : q < W.r) : (if W.wr (q + 1) = 0 then W.r - 1 else W.wr (q + 1) - 1) = q := by
  unfold wr
  by_cases e : q + 1 = W.r
  · rw [ite_eq_left e, ite_eq_left rfl]; omega
  · rw [ite_eq_right e, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem st_lt {i : ℕ} (hi : i < W.n) : W.st i < W.r := (h.lt i hi).trans_le (st_le h (by omega))

theorem in_E {d : Dart} (hd : W.In d) : W.In (W.E d) := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> interval_cases s <;> simp only [E]
  · exact ⟨sc_lt h h1, by omega⟩
  · exact ⟨pr_lt h h1, by omega⟩
  · exact ⟨h1, by omega⟩
  · exact ⟨by rw [wr_st h h1]; exact st_lt h (sc_lt h h1), by omega⟩
  · exact ⟨h1, by omega⟩
  · exact ⟨by have := h.lt i h1; have := st_le h (show i + 1 ≤ W.n by omega); omega, by omega⟩
  · obtain ⟨a, b, c⟩ := h.ow q h1
    split_ifs with e
    · exact ⟨a, by omega⟩
    · exact ⟨by have := st_le h (show W.ow q + 1 ≤ W.n by omega); omega, by omega⟩
  · obtain ⟨a, b, c⟩ := h.ow q h1
    split_ifs with e
    · exact ⟨pr_lt h a, by omega⟩
    · exact ⟨by omega, by omega⟩
  · exact ⟨h1, by omega⟩

theorem E_E {d : Dart} (hd : W.In d) : W.E (W.E d) = d := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> interval_cases s <;> simp only [E]
  · rw [pr_sc h h1]
  · rw [sc_pr h h1]
  · rw [wr_st h h1, ow_st h (sc_lt h h1), ite_eq_left rfl, pr_sc h h1]
  · rw [ow_last h h1, ite_eq_left (by have := h.lt i h1; omega)]
  · obtain ⟨a, b, c⟩ := h.ow q h1
    split_ifs with e
    · simp only; rw [e, Nat.add_sub_cancel]
    · have : W.ow (q + 1) = W.ow q := ow_eq h a (by omega) (by omega)
      simp only; rw [this, ite_eq_right (by omega), Nat.add_sub_cancel]
  · obtain ⟨a, b, c⟩ := h.ow q h1
    split_ifs with e
    · simp only; rw [wr_st h (pr_lt h a), sc_pr h a, e]
    · have : W.ow (q - 1) = W.ow q := ow_eq h a (by omega) (by omega)
      simp only; rw [this, ite_eq_right (by omega), Nat.sub_add_cancel (by omega)]

/-- the two ends of an edge lie on the same face -/
theorem F_pre_E {d : Dart} (hd : W.In d) (hne : W.E d ≠ d) : W.F (pre (W.E d)) = W.F d := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> interval_cases s <;> simp only [E, pre, F, niS] <;> norm_num [F]
  · rw [sc_pr h h1]
  · rw [wr_st h h1, ow_st h (sc_lt h h1)]
  · have := h.lt i h1; congr 1; omega
  · obtain ⟨a, b, c⟩ := h.ow q h1
    split_ifs with e
    · simp
    · have : W.ow (q + 1) = W.ow q := ow_eq h a (by omega) (by omega)
      simp [this]
  · obtain ⟨a, b, c⟩ := h.ow q h1
    split_ifs with e
    · simp only; norm_num [F]; rw [wr_st h (pr_lt h a), sc_pr h a, e]
    · simp only; norm_num [F]; unfold wr; split_ifs <;> omega
  · exact absurd rfl hne

theorem F_lt {d : Dart} (hd : W.In d) : W.F d < W.r + W.n + 1 := by
  have := r3 h
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> interval_cases s <;> simp only [F]
  any_goals have := sc_lt h h1
  any_goals omega
  · rw [wr_st h h1]; have := st_lt h this; omega
  · have := (h.ow q h1).1; omega
  · have := wr_lt h h1; omega

theorem E_eq {d : Dart} (hd : W.In d) : W.E d = d ↔ ∃ q, d = .p q 2 := by
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> interval_cases s <;> simp only [E] <;> (try split_ifs) <;> simp

/-! ### The tables of the configuration -/

omit h in
@[simp] theorem conf_m : W.conf.m = W.m := rfl
omit h in
@[simp] theorem conf_nF : W.conf.nF = W.r + W.n + 1 := rfl
omit h in
@[simp] theorem conf_k : W.conf.k = W.r := by simp [Conf.k, conf]
omit h in
theorem nC_eq {y : ℕ} (hy : y < W.m) : W.conf.nC y = nS y := get_map_range _ hy
omit h in
theorem ni_eq {d : Dart} (hd : W.In d) : W.conf.ni (W.num d) = W.num (pre d) := by
  rw [num_pre hd]; exact get_map_range _ (num_lt hd)
omit h in
theorem eC_eq {d : Dart} (hd : W.In d) : W.conf.eC (W.num d) = W.num (W.E d) := by
  have := get_map_range (fun y => W.num (W.E (W.dart y))) (num_lt hd); rw [dart_num hd] at this; exact this
omit h in
theorem face_eq {d : Dart} (hd : W.In d) : W.conf.face (W.num d) = W.F d := by
  have := get_map_range (fun y => W.F (W.dart y)) (num_lt hd); rw [dart_num hd] at this; exact this
omit h in
theorem ring_eq {i : ℕ} (hi : i < W.r) : W.conf.ring i = W.num (.p (if i = 0 then W.r - 1 else i - 1) 2) := get_map_range _ hi

theorem inner_iff {d : Dart} (hd : W.In d) : W.conf.inner (W.num d) = true ↔ W.E d ≠ d := by
  simp only [Conf.inner, eC_eq hd, bne_iff_ne, ne_eq]
  exact not_congr ⟨num_inj (in_E h hd) hd, congrArg _⟩

theorem fC_eq {d : Dart} (hd : W.In d) : W.conf.fC (W.num d) = W.num (pre (W.E d)) := by
  rw [Conf.fC, eC_eq hd, ni_eq (in_E h hd)]

omit h in
theorem exists_dart {y : ℕ} (hy : y < W.m) : ∃ d, W.In d ∧ y = W.num d := ⟨_, in_dart hy, (num_dart y).symm⟩

theorem inner_p2 {q : ℕ} (hq : q < W.r) : W.conf.inner (W.num (.p q 2)) = false := by
  rw [← Bool.not_eq_true, inner_iff h (d := .p q 2) ⟨hq, by omega⟩]; simp [E]

/-- one step along a face -/
theorem step {d e : Dart} (hd : W.In d) (h1 : pre (W.E d) = e) (h2 : W.E d ≠ d) : W.conf.inner (W.num d) = true ∧ W.conf.fC (W.num d) = W.num e :=
  ⟨(inner_iff h hd).2 h2, by rw [fC_eq h hd, h1]⟩

/-- from the dart of a ring face to the one that ends it -/
theorem along_ring {q : ℕ} (hq : q < W.r) :
    ∃ j ≤ 2, W.conf.Along j (W.num (.p q 1)) (W.num (.p (if q = 0 then W.r - 1 else q - 1) 2)) := by
  obtain ⟨a, b, c⟩ := h.ow q hq
  have hd : W.In (.p q 1) := ⟨hq, by omega⟩
  by_cases e : W.st (W.ow q) = q
  · have ha := pr_lt h a
    have s1 := step h hd (e := .c (W.pr (W.ow q)) 2) (by simp [E, e, pre, niS]) (by simp [E, e])
    have s2 := step h (d := .c (W.pr (W.ow q)) 2) (e := .p (W.st (W.pr (W.ow q) + 1) - 1) 2) ⟨ha, by omega⟩ (by simp [E, pre, niS]) (by simp [E])
    refine ⟨2, le_rfl, s1.1, ?_⟩
    rw [s1.2]
    refine ⟨s2.1, ?_⟩
    rw [s2.2]
    show W.num _ = W.num _
    congr 2
    by_cases h0 : W.ow q = 0
    · have : q = 0 := by rw [← e, h0, h.st0]
      rw [ite_eq_left this, h0, pr, ite_eq_left rfl, Nat.sub_add_cancel (by have := h.n3; omega), h.stn]
    · have : q ≠ 0 := by
        rw [← e]; intro h'; have := h.lt 0 (by omega); have := mono h (show 0 + 1 ≤ W.ow q by omega) (by omega); omega
      rw [ite_eq_right this, pr, ite_eq_right h0, Nat.sub_add_cancel (by omega), e]
  · have hne : q ≠ 0 := by rintro rfl; omega
    have s1 := step h hd (e := .p (q - 1) 2) (by simp [E, e, pre, niS]) (by simp [E, e])
    exact ⟨1, by omega, s1.1, by rw [s1.2, ite_eq_right hne]; rfl⟩

theorem ring_in {i : ℕ} (hi : i < W.r) : W.In (.p (if i = 0 then W.r - 1 else i - 1) 2) := ⟨by split_ifs <;> omega, by omega⟩

/-- **The wheel is a valid configuration.** -/
theorem spec : W.conf.Spec := by
  have hr3 := r3 h
  have m3 : W.m % 3 = 0 := by unfold m; omega
  constructor
  case nC_lt => intro y hy; rw [conf_m] at *; rw [nC_eq hy]; unfold nS; split_ifs <;> omega
  case ni_lt => intro y hy; obtain ⟨d, hd, rfl⟩ := exists_dart hy; rw [ni_eq hd]; exact num_lt (in_pre hd)
  case n_ni =>
    intro y hy; obtain ⟨d, hd, rfl⟩ := exists_dart hy
    rw [ni_eq hd, nC_eq (num_lt (in_pre hd)), num_pre hd]; unfold nS niS; split_ifs <;> omega
  case eC_lt => intro y hy; obtain ⟨d, hd, rfl⟩ := exists_dart hy; rw [eC_eq hd]; exact num_lt (in_E h hd)
  case ee => intro y hy; obtain ⟨d, hd, rfl⟩ := exists_dart hy; rw [eC_eq hd, eC_eq (in_E h hd), E_E h hd]
  case face_f =>
    intro y hy hi; obtain ⟨d, hd, rfl⟩ := exists_dart hy
    rw [fC_eq h hd, face_eq (in_pre (in_E h hd)), face_eq hd, F_pre_E h hd ((inner_iff h hd).1 hi)]
  case face_lt => intro y hy; obtain ⟨d, hd, rfl⟩ := exists_dart hy; rw [face_eq hd]; exact F_lt h hd
  case cut_ring =>
    intro y hy hi; obtain ⟨d, hd, rfl⟩ := exists_dart hy
    obtain ⟨q, rfl⟩ := (E_eq h hd).1 (not_not.1 fun e => by rw [(inner_iff h hd).2 e] at hi; cases hi)
    have hq : q < W.r := hd.1
    refine ⟨W.wr (q + 1), by rw [conf_k]; exact wr_lt h hq, ?_⟩
    rw [ring_eq (wr_lt h hq)]; rw [back_wr h hq]
  case k_le => rw [conf_k, conf_nF]; omega
  case k_pos => rw [conf_k]; omega
  case ring_lt => intro i hi; rw [conf_k] at hi; rw [ring_eq hi]; exact num_lt (ring_in h hi)
  case ring_cut => intro i hi; rw [conf_k] at hi; rw [ring_eq hi]; exact inner_p2 h (ring_in h hi).1
  case ring_face =>
    intro i hi; rw [conf_k] at hi; rw [ring_eq hi, face_eq (ring_in h hi)]; simp only [F, wr]; split_ifs <;> omega
  case ring_inj =>
    intro i hi j hj e; rw [conf_k] at hi hj; rw [ring_eq hi, ring_eq hj] at e
    have := num_inj (ring_in h hi) (ring_in h hj) e
    simp only [Dart.p.injEq, and_true] at this; split_ifs at this <;> omega
  case ex_inner =>
    have h0 : W.In (.h 0 0) := ⟨by have := h.n3; omega, by omega⟩
    exact ⟨_, num_lt h0, (inner_iff h h0).2 (by simp [E])⟩
  case ring_walk =>
    intro i hi; rw [conf_k] at *
    have hi' : (i + 1) % W.r < W.r := Nat.mod_lt _ (by omega)
    have e : (if (i + 1) % W.r = 0 then W.r - 1 else (i + 1) % W.r - 1) = i := by
      by_cases h1 : i + 1 = W.r
      · rw [h1, Nat.mod_self, ite_eq_left rfl]; omega
      · rw [Nat.mod_eq_of_lt (by omega), ite_eq_right (by omega)]; omega
    rw [ring_eq hi', e, ring_eq hi, ni_eq (d := .p i 2) ⟨hi, by omega⟩]
    obtain ⟨j, hj, ha⟩ := along_ring h hi
    exact ha.walk (inner_p2 h (ring_in h hi).1) (by rw [conf_m]; unfold m; omega)

theorem valid : W.conf.valid = true :=
  Conf.valid_of_spec _ (spec h) fun y hy => by
    have m3 : W.m % 3 = 0 := by unfold m; omega
    rw [conf_m] at hy
    have h1 : nS y < W.m := by unfold nS; split_ifs <;> omega
    rw [nC_eq hy, show W.conf.ni (nS y) = niS (nS y) from get_map_range _ h1]; unfold nS niS; split_ifs <;> omega

/-! ### Every face is connected -/

theorem fC_lt : ∀ y < W.conf.m, W.conf.fC y < W.conf.m := fun y hy => by
  obtain ⟨d, hd, rfl⟩ := exists_dart hy; rw [fC_eq h hd]; exact num_lt (in_pre (in_E h hd))

theorem joined_step {d e : Dart} (hd : W.In d) (h1 : pre (W.E d) = e) (h2 : W.E d ≠ d) : W.conf.Joined (W.num d) (W.num e) := by
  obtain ⟨a, b⟩ := step h hd h1 h2; exact .rel _ _ ⟨num_lt hd, a, b.symm⟩

/-- the dart that stands for the face of `d` -/
def top : Dart → Dart
  | .h _ 0 => .h 0 0
  | .h i 1 => .h i 1
  | .h i _ => .h (W.sc i) 1
  | .c i 0 => .h (W.sc i) 1
  | .c i 1 => .h i 1
  | .c i _ => .p (W.st (W.sc i)) 1
  | .p q 0 => .h (W.ow q) 1
  | .p q 1 => .p q 1
  | .p q _ => .p (W.wr (q + 1)) 1

theorem join_top {d : Dart} (hd : W.In d) : W.conf.Joined (W.num d) (W.num (top (W := W) d)) := by
  have n3 := h.n3
  -- the two darts of a neighbor at the hub
  have a1 : ∀ i < W.n, W.conf.Joined (W.num (.h i 1)) (W.num (.h (W.pr i) 2)) := fun i hi =>
    joined_step h ⟨hi, by omega⟩ (by simp [E, pre, niS]) (by simp [E])
  have a2 : ∀ i < W.n, W.conf.Joined (W.num (.h i 2)) (W.num (.c i 0)) := fun i hi =>
    joined_step h ⟨hi, by omega⟩ (by simp [E, pre, niS]) (by simp [E])
  have a3 : ∀ i < W.n, W.conf.Joined (W.num (.c i 1)) (W.num (.h i 1)) := fun i hi =>
    joined_step h ⟨hi, by omega⟩ (by simp [E, pre, niS]) (by simp [E])
  have b2 : ∀ i < W.n, W.conf.Joined (W.num (.h i 2)) (W.num (.h (W.sc i) 1)) := fun i hi => by
    have := a1 _ (sc_lt h hi); rw [pr_sc h hi] at this; exact .symm _ _ this
  have a4 : ∀ k q, q < W.r → W.st (W.ow q + 1) = q + 1 + k → W.conf.Joined (W.num (.p q 0)) (W.num (.c (W.ow q) 1)) := by
    intro k
    induction k with
    | zero => intro q hq e; exact joined_step h ⟨hq, by omega⟩ (by simp [E, e, pre, niS]) (by simp [E, e])
    | succ k ih =>
      intro q hq e
      obtain ⟨a, b, c⟩ := h.ow q hq
      have ho : W.ow (q + 1) = W.ow q := ow_eq h a (by omega) (by omega)
      have := ih (q + 1) (by have := st_le h (show W.ow q + 1 ≤ W.n by omega); omega) (by rw [ho]; omega)
      rw [ho] at this
      have hne : W.st (W.ow q + 1) ≠ q + 1 := by omega
      exact .trans _ _ _ (joined_step h ⟨hq, by omega⟩ (by simp [E, hne, pre, niS]) (by simp [E, hne])) this
  have a5 : ∀ q < W.r, W.conf.Joined (W.num (.p q 1)) (W.num (.p (if q = 0 then W.r - 1 else q - 1) 2)) := fun q hq => by
    obtain ⟨j, -, hj⟩ := along_ring h hq; exact hj.joined (fC_lt h) (num_lt ⟨hq, by omega⟩)
  rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> interval_cases s <;> simp only [top]
  · -- the hub
    have : ∀ k i, i + k = W.n → 0 < k → W.conf.Joined (W.num (.h i 0)) (W.num (.h 0 0)) := by
      intro k
      induction k with
      | zero => intro i _ h; omega
      | succ k ih =>
        intro i e _
        have s1 : W.conf.Joined (W.num (.h i 0)) (W.num (.h (W.sc i) 0)) := joined_step h ⟨by omega, by omega⟩ (by simp [E, pre, niS]) (by simp [E])
        by_cases hk : k = 0
        · rw [sc, ite_eq_left (by omega)] at s1; exact s1
        · rw [sc, ite_eq_right (by omega)] at s1; exact .trans _ _ _ s1 (ih (i + 1) (by omega) (by omega))
    exact this (W.n - i) i (by omega) (by omega)
  · exact .refl _
  · exact b2 i h1
  · exact .trans _ _ _ (.symm _ _ (a2 i h1)) (b2 i h1)
  · exact a3 i h1
  · have hs := st_lt h (sc_lt h h1)
    have : W.conf.Joined (W.num (.p (W.st (W.sc i)) 1)) (W.num (.c i 2)) := by
      have ho := ow_st h (sc_lt h h1)
      exact joined_step h ⟨hs, by omega⟩ (by simp [E, ho, pr_sc h h1, pre, niS]) (by simp [E, ho])
    exact .symm _ _ this
  · obtain ⟨a, b, c⟩ := h.ow q h1
    exact .trans _ _ _ (a4 (W.st (W.ow q + 1) - (q + 1)) q h1 (by omega)) (a3 _ a)
  · exact .refl _
  · have := a5 _ (wr_lt h h1)
    rw [show (if W.wr (q + 1) = 0 then W.r - 1 else W.wr (q + 1) - 1) = q from back_wr h h1] at this
    exact .symm _ _ this

theorem top_eq {d e : Dart} (hd : W.In d) (he : W.In e) (hF : W.F d = W.F e) : top (W := W) d = top (W := W) e := by
  have key : ∀ d, W.In d → top (W := W) d = if W.F d = W.r + W.n then .h 0 0 else if W.r ≤ W.F d then .h (W.F d - W.r) 1 else .p (W.F d) 1 := by
    intro d hd
    rcases d with ⟨i, s⟩ | ⟨i, s⟩ | ⟨q, s⟩ <;> obtain ⟨h1, h2⟩ := hd <;> interval_cases s <;> simp only [top, F]
    any_goals have := sc_lt h h1
    · simp
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · have := st_lt h this; rw [wr_st h h1, ite_eq_right (by omega), ite_eq_right (by omega)]
    · have := (h.ow q h1).1; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · have := wr_lt h h1; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [key d hd, key e he, hF]

/-- **All darts on one face are joined by steps along it.** -/
theorem conn : W.conf.Conn := by
  intro y hy z hz e
  obtain ⟨d, hd, rfl⟩ := exists_dart hy; obtain ⟨d', hd', rfl⟩ := exists_dart hz
  rw [face_eq hd, face_eq hd'] at e
  have := join_top h hd; rw [top_eq h hd hd' e] at this
  exact .trans _ _ _ this (.symm _ _ (join_top h hd'))

end

end Wheel

end Wheels

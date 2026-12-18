import FourColorGeometry.Fan.FaceColor
import FourColorGeometry.Fan.AdjEdges
import FourColorGeometry.StromquistFan
import Lean632.LiftCheckA

/-! # Stromquist's 2-extension theorem for the port's configuration maps

`StromquistFan`/`Stromquist2Ext` prove the theorem for trace sets.  This file links it to the
port: for a configuration program `cp`,

* `ringTrace_names`: the ring traces of `cpmap cp` (ring read in the port's reducibility
  orientation, `cpring.reverse`) are, after a fixed rotation, exactly the traces of proper
  colorings of the face-adjacency edge list `cpE cp` (a general tool, any `ConfigProg`);
* `cpE_ext`: the program `ext cp = H :: R 1 :: Y :: cp` is a 2-extension of `cp`: its edges are
  five new edges plus the old edges renamed;
* `NT_ext`: so its rotated ring traces are exactly `ext2` of those of `cp`;
* `port_two_extension`: `cpmap cp` is D-reducible iff `cpmap (ext cp)` is (Stromquist 1975);
* `port_fan4_not_dred`: the port programs `fan4Prog n` (the n−4 fan; see `fan4Prog`)
  are not D-reducible, for every n ≥ 5. -/

namespace FourColor
namespace StromquistPort

open _root_.List Hypermap Stromquist

/-! ### Renaming faces renames the edges -/

theorem rotrL_mapS (f : ℕ → ℕ) (n : ℕ) (l : List ℕ) : rotrL n (l.map f) = (rotrL n l).map f := by
  simp [rotrL, map_rotate]

theorem headD_mapS (f : ℕ → ℕ) (l : List ℕ) (d : ℕ) : (l.map f).headD (f d) = f (l.headD d) := by
  cases l <;> rfl

theorem adjE_mapS (f : ℕ → ℕ) : ∀ (cp : CProg) (r k : List ℕ),
    adjE cp (r.map f) (k.map f) = (adjE cp r k).map (Prod.map f f) := by
  intro cp
  induction cp with
  | nil =>
    intro r k
    match r with
    | [] => rfl
    | [_] => rfl
    | [_, _] => rfl
    | _ :: _ :: _ :: _ => rfl
  | cons s cp ih =>
    intro r k
    cases s with
    | R n => simp only [adjE]; rw [rotrL_mapS, ih]
    | Y =>
      match r with
      | [] => rfl
      | [_] => rfl
      | [_, _] => rfl
      | b0 :: b1 :: b2 :: mr =>
        simp only [map_cons, adjE]
        rw [← map_cons, ← map_cons, ih]; rfl
    | H =>
      match r, k with
      | [], _ => rfl
      | [_], _ => rfl
      | _ :: _ :: _, [] => rfl
      | b0 :: b1 :: mr, b1' :: km =>
        simp only [map_cons, adjE]
        rw [← map_cons, ← map_cons, ih, headD_mapS]; rfl
    | _ => rfl

/-! ### Proper colorings of an edge list -/

def Proper (E : List (ℕ × ℕ)) (g : ℕ → Color) : Prop := ∀ e ∈ E, g e.1 ≠ g e.2

/-- The face-adjacency edges of `cpmap cp`, ring faces `0..R-1`, kernel faces `R..R+K-1`. -/
def cpE (cp : CProg) : List (ℕ × ℕ) :=
  adjE cp (range (cprsize cp)) (range' (cprsize cp) (cpksize cp))

theorem singleMask_eq' : ∀ N i : ℕ, singleMask N i = (range N).map (fun p => p == i) := by
  intro N
  induction N with
  | zero => intro i; rfl
  | succ N ih =>
    intro i
    rw [range_succ_eq_map, map_cons, map_map]
    cases i with
    | zero =>
      simp only [singleMask, beq_self_eq_true, cons.injEq, true_and]
      apply (eq_replicate_iff.mpr ⟨by simp, by simp⟩).symm
    | succ i =>
      simp only [singleMask, ih, cons.injEq]
      refine ⟨by simp, ?_⟩
      apply map_congr_left; intro x _; simp

theorem ConfigProg.ryh {cp : CProg} (h : ConfigProg cp) : RYH cp := by
  intro s hs
  have := h.1 s hs
  cases s <;> simp_all [CpStep.IsConfig]

/-- **Adjacency rows of any RYH program, from its edge list.** -/
theorem adjRow_eq (cp : CProg) (hcp : RYH cp) (i : ℕ) : adjRow cp i =
    (range (cprsize cp + cpksize cp)).map (nbr (cpE cp) (fun p => p == i)) := by
  have hrange : range (cprsize cp + cpksize cp) =
      range (cprsize cp) ++ range' (cprsize cp) (cpksize cp) := by
    rw [range_add]; simp [range'_eq_map_range, add_comm]
  have hmask : posMask (cprsize cp) (cpksize cp) i =
      ⟨(range (cprsize cp)).map (fun p => p == i),
        (range' (cprsize cp) (cpksize cp)).map (fun p => p == i)⟩ := by
    rw [posMask, singleMask_eq', hrange, map_append]
    simp
  have hnd : (range (cprsize cp) ++ range' (cprsize cp) (cpksize cp)).Nodup := by
    rw [← hrange]; exact nodup_range
  rw [adjRow, hmask, cpadj_eq_nbr _ _ _ _ hcp hnd (by simp) (by simp), hrange, map_append]
  rfl


theorem adjRow_getD (cp : CProg) (hcp : RYH cp) (a b : ℕ) (hb : b < cprsize cp + cpksize cp) :
    (adjRow cp a).getD b false = nbr (cpE cp) (fun p => p == a) b := by
  rw [adjRow_eq cp hcp, getD_eq_getElem?_getD, getElem?_map, getElem?_range hb]
  rfl

/-! ### The rotated reading of the ring -/

/-- The ring colors of a name coloring, read in the port's reducibility orientation
(`cpring.reverse`) and rotated to start at ring face 2: `h 2, h 1, h 0, h (m-1), …, h 3`. -/
def rl (h : ℕ → Color) (m : ℕ) : List Color :=
  h 2 :: h 1 :: h 0 :: ((range' 3 (m - 3)).map h).reverse

theorem rl_eq (h : ℕ → Color) (n : ℕ) :
    rl h (n + 3) = (((range (n + 3)).map h).reverse).rotate n := by
  have e : range (n + 3) = [0, 1, 2] ++ range' 3 n := by
    rw [range_eq_range', show n + 3 = 3 + n by omega, ← range'_append]; rfl
  rw [e, map_append, reverse_append]
  have hl : (((range' 3 n).map h).reverse).length = n := by simp
  have hr := rotate_append_length_eq ((map h (range' 3 n)).reverse) ((map h [0, 1, 2]).reverse)
  rw [hl] at hr
  rw [hr]
  simp [rl]

/-- Name colorings with proper edges, read as rotated ring traces. -/
def NT (cp : CProg) (et : List Color) : Prop :=
  ∃ g : ℕ → Color, Proper (cpE cp) g ∧ (0 : Color) ∉ trace (rl g (cprsize cp)) ∧
    et = trace (rl g (cprsize cp))

/-- Ring traces of `cpmap cp`, ring read in the port's reducibility orientation. -/
def RTr (cp : CProg) : List Color → Prop :=
  (cpmap cp).map.RingTrace (cpmap cp).cpring.reverse

section link
variable {cp : CProg} (hcfg : ConfigProg cp)
include hcfg

omit hcfg in
theorem cpring_map_eq (k : (cpmap cp).Dart → Color) :
    (cpmap cp).cpring.map k = (range (cprsize cp)).map (fun p =>
      if h : p < ((cpmap cp).cpring ++ cpker cp).length then
        k (((cpmap cp).cpring ++ cpker cp)[p]) else 0) := by
  have hR : (cpmap cp).cpring.length = cprsize cp := size_ring_cpmap cp
  apply ext_getElem (by simp [hR])
  intro i h1 h2
  simp only [getElem_map, getElem_range]
  simp only [length_map] at h1
  have hi : i < ((cpmap cp).cpring ++ cpker cp).length := by
    rw [length_append]; omega
  rw [dif_pos hi, List.getElem_append_left h1]

theorem trace_rl_eq (k : (cpmap cp).Dart → Color) (h3 : 3 ≤ cprsize cp) :
    trace (rl (fun p => if h : p < ((cpmap cp).cpring ++ cpker cp).length then
        k (((cpmap cp).cpring ++ cpker cp)[p]) else 0) (cprsize cp)) =
      (trace ((cpmap cp).cpring.reverse.map k)).rotate (cprsize cp - 3) := by
  obtain ⟨n, hn⟩ : ∃ n, cprsize cp = n + 3 := ⟨cprsize cp - 3, by omega⟩
  rw [map_reverse, cpring_map_eq k, hn, rl_eq, trace_rotate]
  simp

/-- **Ring traces of a configuration = traces of proper colorings of its edge list**
(rotated reading; any configuration program with ring ≥ 3). -/
theorem ringTrace_names (h3 : 3 ≤ cprsize cp) (et : List Color) :
    rotSet (cprsize cp - 3) (RTr cp) et ↔ NT cp et := by
  have hcp := ConfigProg.ryh hcfg
  have hLl := length_L hcfg
  constructor
  · rintro ⟨s, ⟨k, hk, rfl⟩, rfl⟩
    refine ⟨_, ?_, ?_, (trace_rl_eq hcfg k h3).symm⟩
    · intro e he
      have sup := adjE_support cp _ _ e.1 e.2 he
      simp only [mem_append, mem_range, mem_range'_1] at sup
      have h1 : e.1 < cprsize cp + cpksize cp := by omega
      have h2 : e.2 < cprsize cp + cpksize cp := by omega
      have hb : (adjRow cp e.2).getD e.1 false = true := by
        rw [adjRow_getD cp hcp _ _ h1]
        simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
        exact ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      have := names_of_coloring hcfg hk h2 h1 hb
      simp only
      rw [dif_pos (by rw [hLl]; exact h1), dif_pos (by rw [hLl]; exact h2)]
      exact Ne.symm this
    · rw [trace_rl_eq hcfg k h3, mem_rotate, map_reverse, trace_reverse, mem_rotate, mem_reverse]
      exact hk.zero_notMem_trace_cpring _
  · rintro ⟨g, hg, -, rfl⟩
    obtain ⟨c, hc, hcL⟩ := coloring_of_names hcfg g (by
      intro a b ha hb hab
      rw [adjRow_getD cp hcp _ _ hb] at hab
      simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
      obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hab
      · have := hg e he; rw [h1, h2] at this; exact Ne.symm this
      · have := hg e he; rw [h1, h2] at this; exact this)
    refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
    rw [← trace_rl_eq hcfg c h3]
    congr 1
    unfold rl
    have : ∀ p, p < cprsize cp → (if h : p < ((cpmap cp).cpring ++ cpker cp).length then
        c (((cpmap cp).cpring ++ cpker cp)[p]) else 0) = g p := by
      intro p hp
      have hp' : p < ((cpmap cp).cpring ++ cpker cp).length := by rw [hLl]; omega
      rw [dif_pos hp', hcL p hp']
    beta_reduce
    rw [this 2 (by omega), this 1 (by omega), this 0 (by omega)]
    congr 4
    apply map_congr_left
    intro x hx
    simp only [mem_range'_1] at hx
    exact (this x (by omega)).symm

end link

/-- A proper name coloring gives a ring trace, so its trace has no `c0`. -/
theorem nz_of_proper {cp : CProg} (hcfg : ConfigProg cp) (h3 : 3 ≤ cprsize cp) {g : ℕ → Color}
    (hg : Proper (cpE cp) g) : (0 : Color) ∉ trace (rl g (cprsize cp)) := by
  have hcp := ConfigProg.ryh hcfg
  have hLl := length_L hcfg
  obtain ⟨c, hc, hcL⟩ := coloring_of_names hcfg g (by
    intro a b ha hb hab
    rw [adjRow_getD cp hcp _ _ hb] at hab
    simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hab
    · have := hg e he; rw [h1, h2] at this; exact Ne.symm this
    · have := hg e he; rw [h1, h2] at this; exact this)
  have hrot : (rotSet (cprsize cp - 3) (RTr cp)) (trace (rl g (cprsize cp))) := by
    refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
    rw [← trace_rl_eq hcfg c h3]
    congr 1
    unfold rl
    have : ∀ p, p < cprsize cp → (if h : p < ((cpmap cp).cpring ++ cpker cp).length then
        c (((cpmap cp).cpring ++ cpker cp)[p]) else 0) = g p := by
      intro p hp
      have hp' : p < ((cpmap cp).cpring ++ cpker cp).length := by rw [hLl]; omega
      rw [dif_pos hp', hcL p hp']
    beta_reduce
    rw [this 2 (by omega), this 1 (by omega), this 0 (by omega)]
    congr 4
    apply map_congr_left
    intro x hx
    simp only [mem_range'_1] at hx
    exact (this x (by omega)).symm
  obtain ⟨g', -, h0, he⟩ := (ringTrace_names hcfg h3 _).mp hrot
  rw [he]; exact h0

/-! ### Rotation steps do not change D-reducibility -/

/-- Port D-reducibility of a configuration program (ring read as in `CReducible`). -/
def PDRed (cp : CProg) : Prop := DRed (cprsize cp) (RTr cp)

theorem dred_congr {m : ℕ} {P Q : List Color → Prop} (h : ∀ et, P et ↔ Q et) :
    DRed m P ↔ DRed m Q := by
  have : P = Q := funext fun et => propext (h et)
  rw [this]

theorem rtr_R (n : ℕ) (cp : CProg) (et : List Color) :
    RTr (.R n :: cp) et ↔ rotSet ((cpmap cp).cpring.length - n % (cpmap cp).cpring.length)
      (RTr cp) et := by
  show (∃ k : (cpmap cp).Dart → Color, (cpmap cp).map.Coloring k ∧
      et = trace (((cpmap cp).map.cpring ((cpmap cp).map.ecpRPoint (cpmap cp).point n)).reverse.map k)) ↔
    rotSet _ (fun et => ∃ k, (cpmap cp).map.Coloring k ∧ et = trace ((cpmap cp).cpring.reverse.map k)) et
  rw [Hypermap.cpring_ecpR, reverse_rotate]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, by rw [map_rotate, trace_rotate]; rfl⟩
  · rintro ⟨s, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, by rw [map_rotate, trace_rotate]; rfl⟩

/-- **A ring rotation step does not change D-reducibility.** -/
theorem pdred_R (n : ℕ) (cp : CProg) : PDRed (.R n :: cp) ↔ PDRed cp := by
  unfold PDRed
  rw [show cprsize (.R n :: cp) = cprsize cp from rfl, dred_congr (rtr_R n cp)]
  exact ⟨dred_of_rotSet _, dred_rotSet _⟩

/-! ### The 2-extension step of a program -/

/-- `ext cp`: add an ear `y` (`Y`) next to ring faces 0 and `R-1`... then enclose ring face 0
(`H` after `R 1`) by a new face `x`.  Ring face `v0` (old name 1, new name `R+1`) becomes a
kernel face adjacent to four ring faces: a 2-extension in Stromquist's sense. -/
def ext (cp : CProg) : CProg := .H :: .R 1 :: .Y :: cp

def fR (R x : ℕ) : ℕ := if x = 0 then R else if x = 1 then R + 1 else if x < R then x else x + 2

def new5 (R : ℕ) : List (ℕ × ℕ) := [(1, 0), (1, R + 1), (1, 2), (0, R), (0, R + 1)]

theorem cprsize_ext (cp : CProg) : cprsize (ext cp) = cprsize cp + 1 := rfl
theorem cpksize_ext (cp : CProg) : cpksize (ext cp) = cpksize cp + 1 := rfl

theorem configProg_ext {cp : CProg} (h : ConfigProg cp) : ConfigProg (ext cp) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [ext, mem_cons] at hs
    rcases hs with rfl | rfl | rfl | hs
    · trivial
    · trivial
    · trivial
    · exact h.1 s hs
  · have hne := h.ne_nil
    simp only [ext]
    rw [getLast?_cons_cons, getLast?_cons_cons, getLast?_cons, h.2]
    simp

theorem configProg_R {cp : CProg} (n : ℕ) (h : ConfigProg cp) : ConfigProg (.R n :: cp) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [mem_cons] at hs
    rcases hs with rfl | hs
    · trivial
    · exact h.1 s hs
  · rw [getLast?_cons, h.2]; simp

theorem map_fR_range (m : ℕ) : (range (m + 2)).map (fR (m + 2)) = (m + 2) :: (m + 3) :: range' 2 m := by
  rw [show range (m + 2) = 0 :: 1 :: range' 2 m by rw [range_eq_range']; rfl, map_cons, map_cons]
  have h0 : fR (m + 2) 0 = m + 2 := by simp [fR]
  have h1 : fR (m + 2) 1 = m + 3 := by simp [fR]
  rw [h0, h1]
  congr 2
  conv_rhs => rw [← map_id (range' 2 m)]
  apply map_congr_left
  intro x hx
  simp only [mem_range'_1] at hx
  simp only [id, fR]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem map_fR_range' (m K : ℕ) : (range' (m + 2) K).map (fR (m + 2)) = range' (m + 4) K := by
  have : (range' (m + 2) K).map (fR (m + 2)) = (range' (m + 2) K).map (2 + ·) := by
    apply map_congr_left
    intro x hx
    simp only [mem_range'_1] at hx
    simp only [fR]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
  rw [this, map_add_range']
  congr 1; omega

/-- **The edges of a 2-extension step.** -/
theorem cpE_ext (cp : CProg) (m : ℕ) (hR : cprsize cp = m + 2) :
    cpE (ext cp) = new5 (m + 2) ++ (cpE cp).map (Prod.map (fR (m + 2)) (fR (m + 2))) := by
  have e1 : range (cprsize (ext cp)) = 0 :: 1 :: 2 :: range' 3 m := by
    rw [cprsize_ext, hR, range_eq_range']; rfl
  have e2 : range' (cprsize (ext cp)) (cpksize (ext cp)) = (m + 3) :: range' (m + 4) (cpksize cp) := by
    rw [cprsize_ext, cpksize_ext, hR]; rfl
  unfold cpE
  rw [e1, e2]
  have e4 : rotrL 1 (0 :: (m + 3) :: 2 :: range' 3 m) = (m + 2) :: 0 :: (m + 3) :: range' 2 m := by
    have hl : 0 :: (m + 3) :: 2 :: range' 3 m = (0 :: (m + 3) :: range' 2 m) ++ [m + 2] := by
      rw [show 2 :: range' 3 m = range' 2 (m + 1) from rfl, range'_concat]
      simp; omega
    have hlen : (0 :: (m + 3) :: range' 2 m).length = m + 2 := by simp
    rw [rotrL, hl]
    have : ((0 :: (m + 3) :: range' 2 m) ++ [m + 2]).length - 1 % ((0 :: (m + 3) :: range' 2 m) ++ [m + 2]).length = m + 2 := by
      simp
    rw [this, ← hlen, rotate_append_length_eq]
    rfl
  show (1, 0) :: (1, m + 3) :: (1, 2) ::
      adjE (.R 1 :: .Y :: cp) (0 :: (m + 3) :: 2 :: range' 3 m) (range' (m + 4) (cpksize cp)) = _
  show (1, 0) :: (1, m + 3) :: (1, 2) ::
      adjE (.Y :: cp) (rotrL 1 (0 :: (m + 3) :: 2 :: range' 3 m)) (range' (m + 4) (cpksize cp)) = _
  rw [e4]
  show (1, 0) :: (1, m + 3) :: (1, 2) :: (0, m + 2) :: (0, m + 3) ::
      adjE cp ((m + 2) :: (m + 3) :: range' 2 m) (range' (m + 4) (cpksize cp)) = _
  rw [← map_fR_range, ← map_fR_range', adjE_mapS, hR]
  rfl

/-! ### Traces of the extended program -/

theorem trace_cons3 (x y u : Color) (V : List Color) :
    trace (x :: y :: u :: V) = (x + y) :: (y + u) :: (trace (x :: u :: V)).tail := by
  rw [trace_cons, trace_cons]; rfl

theorem rl_succ (G : ℕ → Color) (n : ℕ) :
    rl G (n + 4) = G 2 :: G 1 :: G 0 :: G (n + 3) :: ((range' 3 n).map G).reverse := by
  unfold rl
  rw [show n + 4 - 3 = n + 1 by omega, range'_concat, map_append, reverse_append]
  simp only [map_cons, map_nil, reverse_cons, reverse_nil, nil_append, cons_append]
  rw [show 3 + 1 * n = n + 3 by omega]

theorem trace_rl_big (G : ℕ → Color) (n : ℕ) :
    trace (rl G (n + 4)) = (G 2 + G 1) :: (G 1 + G 0) :: (G 0 + G (n + 3)) ::
      (trace (G 2 :: G (n + 3) :: ((range' 3 n).map G).reverse)).tail := by
  rw [rl_succ, trace_cons3, trace_cons3]; rfl

theorem trace_rl_small (g : ℕ → Color) (n : ℕ) :
    trace (rl g (n + 3)) = (g 2 + g 1) :: (g 1 + g 0) ::
      (trace (g 2 :: g 0 :: ((range' 3 n).map g).reverse)).tail := by
  unfold rl
  rw [show n + 3 - 3 = n by omega, trace_cons3]

theorem r0_of_edges : ∀ G2 G1 G0 Gr Gv : Color, G2 + Gv ≠ 0 → Gv + Gr ≠ 0 → G1 ≠ G2 → G1 ≠ G0 →
    G0 ≠ Gr → G1 ≠ Gv → G0 ≠ Gv →
    r0 (G2 + Gv) (Gv + Gr) (G2 + G1) (G1 + G0) (G0 + Gr) = true := by decide

theorem edges_of_r0 : ∀ g2 g1 g0 p q r : Color, r0 (g2 + g1) (g1 + g0) p q r = true →
    g2 + p ≠ g2 + p + q ∧ g2 + p ≠ g1 ∧ g2 + p ≠ g2 ∧ g2 + p + q ≠ g0 ∧ g2 + p + q ≠ g1 ∧
    g2 + (g2 + p) = p ∧ (g2 + p) + (g2 + p + q) = q ∧ (g2 + p + q) + g0 = r ∧
    p ≠ 0 ∧ q ≠ 0 ∧ r ≠ 0 := by decide

def finv (n y : ℕ) : ℕ :=
  if y = n + 3 then 0 else if y = n + 4 then 1 else if y < n + 3 then y else y - 2

theorem fR_two (n : ℕ) : fR (n + 3) 2 = 2 := by simp [fR]
theorem fR_one (n : ℕ) : fR (n + 3) 1 = n + 4 := by simp [fR]
theorem fR_zero (n : ℕ) : fR (n + 3) 0 = n + 3 := by simp [fR]
theorem fR_mid (n x : ℕ) (h1 : 3 ≤ x) (h2 : x < n + 3) : fR (n + 3) x = x := by
  simp only [fR]; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

/-- **The rotated ring traces of `ext cp` are exactly `ext2` of those of `cp`.** -/
theorem NT_ext {cp : CProg} (hcfg : ConfigProg cp) {n : ℕ} (hR : cprsize cp = n + 3)
    (et : List Color) : NT (ext cp) et ↔ ext2 (NT cp) et := by
  have hE : cpE (ext cp) = new5 (n + 3) ++ (cpE cp).map (Prod.map (fR (n + 3)) (fR (n + 3))) :=
    cpE_ext cp (n + 1) hR
  have hRe : cprsize (ext cp) = n + 4 := by rw [cprsize_ext, hR]
  have h3 : 3 ≤ cprsize cp := by omega
  unfold NT
  rw [hRe]
  constructor
  · rintro ⟨G, hG, h0, rfl⟩
    have hn5 : ∀ e ∈ new5 (n + 3), G e.1 ≠ G e.2 := fun e he =>
      hG e (by rw [hE]; exact mem_append_left _ he)
    have e10 := hn5 (1, 0) (by simp [new5])
    have e1v := hn5 (1, n + 3 + 1) (by simp [new5])
    have e12 := hn5 (1, 2) (by simp [new5])
    have e0r := hn5 (0, n + 3) (by simp [new5])
    have e0v := hn5 (0, n + 3 + 1) (by simp [new5])
    set g : ℕ → Color := fun x => G (fR (n + 3) x) with hgdef
    have hg : Proper (cpE cp) g := fun e he =>
      hG _ (by rw [hE]; exact mem_append_right _ (mem_map_of_mem he))
    have hW : ((range' 3 n).map g).reverse = ((range' 3 n).map G).reverse := by
      congr 1
      apply map_congr_left
      intro x hx
      simp only [mem_range'_1] at hx
      simp only [hgdef]; rw [fR_mid n x (by omega) (by omega)]
    have hsmall : trace (rl g (n + 3)) = (G 2 + G (n + 4)) :: (G (n + 4) + G (n + 3)) ::
        (trace (G 2 :: G (n + 3) :: ((range' 3 n).map G).reverse)).tail := by
      rw [trace_rl_small, hW]
      simp only [hgdef, fR_two, fR_one, fR_zero]
    have hnz := nz_of_proper hcfg h3 hg
    rw [hR, hsmall] at hnz
    simp only [mem_cons, not_or] at hnz
    obtain ⟨na, nb, -⟩ := hnz
    refine ⟨G 2 + G (n + 4), G (n + 4) + G (n + 3), _, _, _, _, trace_rl_big G n, ?_, g, hg, ?_, ?_⟩
    · exact r0_of_edges _ _ _ _ _ (Ne.symm na) (Ne.symm nb) e12 e10 e0r e1v e0v
    · exact nz_of_proper hcfg h3 hg
    · rw [hR, hsmall]
  · rintro ⟨a, b, p, q, r, t, rfl, hr0, g, hg, h0, hab⟩
    rw [hR, trace_rl_small] at hab
    rw [hR] at h0
    simp only [cons.injEq] at hab
    obtain ⟨rfl, rfl, rfl⟩ := hab
    obtain ⟨f1, f2, f3, f4, f5, a1, a2, a3, pn, qn, rn⟩ := edges_of_r0 _ _ _ _ _ _ hr0
    let G : ℕ → Color := fun y =>
      if y = 0 then g 2 + p + q else if y = 1 then g 2 + p else g (finv n y)
    have hGf : ∀ x, G (fR (n + 3) x) = g x := by
      intro x
      by_cases h0 : x = 0
      · subst h0; simp [G, fR, finv]
      by_cases h1 : x = 1
      · subst h1; simp [G, fR, finv]
      by_cases h2 : x < n + 3
      · have : fR (n + 3) x = x := by simp [fR, h0, h1, h2]
        rw [this]; simp only [G, finv]
        rw [if_neg h0, if_neg h1, if_neg (by omega), if_neg (by omega), if_pos h2]
      · have : fR (n + 3) x = x + 2 := by simp [fR, h0, h1, h2]
        rw [this]; simp only [G, finv]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
          if_neg (by omega)]
        congr 1
    have G2 : G 2 = g 2 := by rw [← fR_two n]; exact hGf 2
    have G1 : G 1 = g 2 + p := by simp [G]
    have G0 : G 0 = g 2 + p + q := by simp [G]
    have Gr : G (n + 3) = g 0 := by rw [← fR_zero n]; exact hGf 0
    have Gv : G (n + 4) = g 1 := by rw [← fR_one n]; exact hGf 1
    have hW : ((range' 3 n).map G).reverse = ((range' 3 n).map g).reverse := by
      congr 1
      apply map_congr_left
      intro x hx
      simp only [mem_range'_1] at hx
      have := hGf x
      rwa [fR_mid n x (by omega) (by omega)] at this
    have hbig : trace (rl G (n + 4)) = p :: q :: r ::
        (trace (g 2 :: g 0 :: ((range' 3 n).map g).reverse)).tail := by
      rw [trace_rl_big, hW, G2, G1, G0, Gr, a1, a2, a3]
    refine ⟨G, ?_, ?_, hbig.symm⟩
    · rw [hE]
      intro e he
      rcases mem_append.mp he with he | he
      · simp only [new5, mem_cons, not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl
        · simp only; rw [G1, G0]; exact f1
        · simp only; rw [G1, show n + 3 + 1 = n + 4 from rfl, Gv]; exact f2
        · simp only; rw [G1, G2]; exact f3
        · simp only; rw [G0, Gr]; exact f4
        · simp only; rw [G0, show n + 3 + 1 = n + 4 from rfl, Gv]; exact f5
      · obtain ⟨e0, he0, rfl⟩ := mem_map.mp he
        simp only [Prod.map]
        rw [hGf, hGf]
        exact hg e0 he0
    · rw [hbig]
      rw [trace_rl_small] at h0
      simp only [mem_cons, not_or] at h0 ⊢
      exact ⟨Ne.symm pn, Ne.symm qn, Ne.symm rn, h0.2.2⟩

/-! ### The port-level theorem -/

theorem pdred_iff_NT {cp : CProg} (hcfg : ConfigProg cp) {n : ℕ} (hR : cprsize cp = n + 3) :
    PDRed cp ↔ DRed (n + 3) (NT cp) := by
  unfold PDRed
  rw [hR, ← dred_congr (ringTrace_names hcfg (by omega)), hR, show n + 3 - 3 = n by omega]
  exact ⟨dred_rotSet _, dred_of_rotSet _⟩

/-- **Stromquist's 2-extension theorem for the port's configuration maps**: a configuration
program (ring ≥ 3) is D-reducible iff its 2-extension `ext cp` is. -/
theorem port_two_extension {cp : CProg} (hcfg : ConfigProg cp) (h3 : 3 ≤ cprsize cp) :
    PDRed cp ↔ PDRed (ext cp) := by
  obtain ⟨n, hn⟩ : ∃ n, cprsize cp = n + 3 := ⟨cprsize cp - 3, by omega⟩
  rw [pdred_iff_NT hcfg hn, pdred_iff_NT (configProg_ext hcfg) (show cprsize (ext cp) = (n + 1) + 3 by
    rw [cprsize_ext, hn]), dred_congr (NT_ext hcfg hn)]
  exact stromquist_two_extension' (NT cp) (n + 1)

/-! ### The Pentagon and the n−4 fan programs -/

def P5 : CProg := ext [.R 1, .Y, .Y]

theorem configProg_P5 : ConfigProg P5 := by
  refine configProg_ext ⟨?_, rfl⟩
  intro s hs
  simp only [mem_cons, not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl <;> trivial

theorem cpE_P5 : cpE P5 = [(1, 0), (1, 5), (1, 2), (0, 4), (0, 5), (4, 3), (4, 5), (5, 3), (5, 2),
    (3, 2)] := by decide

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 100000 in
theorem pent_of_edges : ∀ x0 x1 x2 x3 x4 x5 : Color, x1 ≠ x0 → x1 ≠ x5 → x1 ≠ x2 → x0 ≠ x4 →
    x0 ≠ x5 → x4 ≠ x3 → x4 ≠ x5 → x5 ≠ x3 → x5 ≠ x2 → x3 ≠ x2 →
    pentB (trace [x2, x1, x0, x4, x3]) = true := by decide +kernel

theorem dred_mono {m : ℕ} {P Q : List Color → Prop} (h : DRed m P) (hPQ : ∀ x, P x → Q x) :
    DRed m Q := by
  intro κ hκ P' hP' hκ'
  obtain ⟨e, hp, hq⟩ := h κ hκ P' hP' hκ'
  exact ⟨e, hPQ _ hp, hq⟩

/-- **The Pentagon program is not D-reducible** (port level). -/
theorem P5_not_pdred : ¬ PDRed P5 := by
  rw [pdred_iff_NT configProg_P5 (show cprsize P5 = 2 + 3 from rfl)]
  intro h
  apply pent_not_dred
  refine dred_mono h ?_
  rintro et ⟨g, hg, -, rfl⟩
  rw [cpE_P5] at hg
  have H := fun a b (h : (a, b) ∈ [(1, 0), (1, 5), (1, 2), (0, 4), (0, 5), (4, 3), (4, 5), (5, 3),
    (5, 2), (3, 2)]) => hg (a, b) h
  exact pent_of_edges _ _ _ _ _ _ (H 1 0 (by simp)) (H 1 5 (by simp)) (H 1 2 (by simp))
    (H 0 4 (by simp)) (H 0 5 (by simp)) (H 4 3 (by simp)) (H 4 5 (by simp)) (H 5 3 (by simp))
    (H 5 2 (by simp)) (H 3 2 (by simp))

/-- Programs built from the Pentagon by 2-extension steps, each after a ring rotation `R b`
(list read last step first). -/
def chainP : List ℕ → CProg
  | [] => P5
  | b :: bs => ext (.R b :: chainP bs)

theorem configProg_chainP : ∀ bs, ConfigProg (chainP bs)
  | [] => configProg_P5
  | b :: bs => configProg_ext (configProg_R b (configProg_chainP bs))

theorem cprsize_chainP : ∀ bs : List ℕ, cprsize (chainP bs) = bs.length + 5
  | [] => rfl
  | b :: bs => by
    show cprsize (chainP bs) + 1 = _
    rw [cprsize_chainP bs]; simp

/-- **Every Pentagon 2-extension chain program is not D-reducible** (port level). -/
theorem chainP_not_pdred : ∀ bs, ¬ PDRed (chainP bs)
  | [] => P5_not_pdred
  | b :: bs => by
    show ¬ PDRed (ext (.R b :: chainP bs))
    rw [← port_two_extension (configProg_R b (configProg_chainP bs))
      (by show 3 ≤ cprsize (chainP bs); rw [cprsize_chainP]; omega), pdred_R]
    exact chainP_not_pdred bs

/-- The n−4 fan (hub of valence `n` joined to `n − 4` consecutive fives) as a port program.
That `cpmap (fan4Prog n)` is the n−4 fan is checked outside Lean, not proved here: its edge list
`cpE` matches an independently built n−4 fan by graph isomorphism for n = 5..14. -/
def fan4Prog (n : ℕ) : CProg := chainP (1 :: List.replicate (n - 5) 0)

theorem cprsize_fan4Prog (n : ℕ) (hn : 5 ≤ n) : cprsize (fan4Prog n) = n + 1 := by
  rw [fan4Prog, cprsize_chainP]; simp; omega

/-- **The n−4 fan is not D-reducible, for every n ≥ 5** (port configuration maps, ring read as
in the port's `CReducible`). -/
theorem port_fan4_not_dred (n : ℕ) : ¬ PDRed (fan4Prog n) := chainP_not_pdred _

end StromquistPort
end FourColor

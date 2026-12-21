-- Modified copy of FourColor/Unavoidability.lean from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.RedpartSound
import FourColor.Recv7A
import FourColor.Recv7B
import FourColor.Present5Defs
import FourColor.Present6Defs
import FourColor.Present7Defs
import FourColor.Present8Defs
import FourColor.Present9Defs

/-!
# Unavoidability

Collating the seven presentations.  A minimal counter-example carries a face of
positive charge; discharging bounds its arity between five and eleven, and each
of the seven presentation scripts rules out one of those arities.  So there is
no minimal counter-example.

The scripts themselves are hypotheses here, so that the collation is checked
independently of the computations that discharge them.
-/

namespace FourColor

namespace Hypermap

variable {D : Type} [Finite D] {G : Hypermap D}

/-- The receiver-side check: with the receiving spoke (spoke 2) of arity at
least 9, at most five source rules of a hub of arity `n` apply.  The rules are
first sorted against that part, so that rules needing a smaller receiver are
discarded before the search. -/
def chkRecv (n : ℕ) : Bool :=
  let p := Part.splitPart .spoke 2 8 false (Part.free n)
  let sd := sortDrules p (druleFork Part.conversePart n).source
  decide (sd.nbForced ≤ 5) &&
    checkDbound1Rec theRedpart (sd.straddling.length + 1) p sd.straddling (5 - sd.nbForced)

/-- `chkRecv` against a literal rule fork of the arity: the source rules are read from the fork the
presentation modules already checked, instead of being selected from all of `theDrules` again. -/
def chkRecvF {n : ℕ} (rf : DruleFork Part.conversePart n) : Bool :=
  let p := Part.splitPart .spoke 2 8 false (Part.free n)
  let sd := sortDrules p rf.source
  decide (sd.nbForced ≤ 5) &&
    checkDbound1Rec theRedpart (sd.straddling.length + 1) p sd.straddling (5 - sd.nbForced)

theorem chkRecv_of {n : ℕ} (rf : DruleFork Part.conversePart n) (h : chkRecvF rf = true) :
    chkRecv n = true := by
  have hs : (druleFork Part.conversePart n).source = rf.source := rf.source_eq.symm
  unfold chkRecv; rw [hs]; exact h

omit [Finite D] in
theorem recv_bound {redp : Part → Bool}
    (hredp : ∀ (z : D) (q : Part), redp q = true → ¬ G.ExactFitp z q)
    (hred : redp = theRedpart) (hpenta : G.Pentagonal) {x : D} {n : ℕ}
    (hn : G.arity x = n) (h9 : 8 < G.arity (G.edge (G.face (G.face x))))
    (hgs : Part.GoodSplit .spoke 2 8 (Part.free n)) (hc : chkRecv n = true) :
    G.dbound1 (druleFork Part.conversePart n).source x ≤ 5 := by
  subst hred
  have hfit0 : G.ExactFitp x (Part.free n) := hn ▸ G.exact_fitp_free hpenta x
  have hfit : G.ExactFitp x (Part.splitPart .spoke 2 8 false (Part.free n)) := by
    refine (G.exact_fitp_split hpenta .spoke 2 8 (Part.free n) hgs false x).mpr ⟨?_, hfit0⟩
    simpa [PRange.SplitCond, SubpartLoc.dart] using h9
  unfold chkRecv at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [G.sort_dbound1_eq hfit.2]
  have := checkDbound1Rec_le hredp _ _ _ _ x hfit hc.2
  omega

-- One receiver check per hub size, as separate theorems: kernel memory follows the work of each theorem.
set_option maxRecDepth 100000 in
theorem chkRecv5_ok : chkRecv 5 = true := chkRecv_of rf5 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem chkRecv6_ok : chkRecv 6 = true := chkRecv_of rf6 (by decide +kernel)

/-- `chkRecvF` from its top-level branches (`checkDbound1Rec_of_take`). -/
theorem chkRecvF_of_take {n : ℕ} (rf : DruleFork Part.conversePart n) (L f : ℕ)
    (hL : (sortDrules (Part.splitPart .spoke 2 8 false (Part.free n)) rf.source).straddling.length = L)
    (hf : (sortDrules (Part.splitPart .spoke 2 8 false (Part.free n)) rf.source).nbForced = f)
    (h5 : f ≤ 5) (h : ∀ k, k < L → recvT rf L f k = true) :
    chkRecvF rf = true := by
  unfold chkRecvF
  simp only [hf, h5, decide_true, Bool.true_and]
  exact checkDbound1Rec_of_take _ _ _ _ _ (by omega) (by rw [hL]; exact h)

-- The hub 7 receiver check is the heavy one (about 4.5 GB in one theorem); its 468 top-level
-- branches are checked in ten ranges.
theorem chkRecv7_ok : chkRecv 7 = true := by
  refine chkRecv_of rf7 (chkRecvF_of_take rf7 468 0 (by decide +kernel) (by decide +kernel) (by omega) ?_)
  intro k hk
  by_cases h0 : k < 12
  · exact all_range'_mem (k := k) recv7_g0 (by omega) (by omega)
  by_cases h1 : k < 25
  · exact all_range'_mem (k := k) recv7_g1 (by omega) (by omega)
  by_cases h2 : k < 40
  · exact all_range'_mem (k := k) recv7_g2 (by omega) (by omega)
  by_cases h3 : k < 60
  · exact all_range'_mem (k := k) recv7_g3 (by omega) (by omega)
  by_cases h4 : k < 85
  · exact all_range'_mem (k := k) recv7_g4 (by omega) (by omega)
  by_cases h5 : k < 120
  · exact all_range'_mem (k := k) recv7_g5 (by omega) (by omega)
  by_cases h6 : k < 170
  · exact all_range'_mem (k := k) recv7_g6 (by omega) (by omega)
  by_cases h7 : k < 240
  · exact all_range'_mem (k := k) recv7_g7 (by omega) (by omega)
  by_cases h8 : k < 330
  · exact all_range'_mem (k := k) recv7_g8 (by omega) (by omega)
  exact all_range'_mem (k := k) recv7_g9 (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem chkRecv8_ok : chkRecv 8 = true := chkRecv_of rf8 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem chkRecv9_ok : chkRecv 9 = true := chkRecv_of rf9 (by decide +kernel)

set_option maxHeartbeats 0 in
/-- At most five discharge rules send charge across a border into a face of
arity at least nine: the source rules of a hub of arity outside `[5, 9]` are
empty, and for the five arities in range the bound is a computation.  (With
the slack rules the bound fails for receivers of arity 5 to 8, which the
presentations handle; only receivers of arity at least 12 are needed.) -/
theorem dscore1_le_five (hred : RedpartSound theRedpart)
    (hmin : G.MinimalCounterExample) (y : D) (hy9 : 9 ≤ G.arity (G.edge y)) :
    G.dscore1 y ≤ 5 := by
  have hpenta : G.Pentagonal := hmin.pentagonal
  have hredp : ∀ (z : D) (q : Part), theRedpart q = true → ¬ G.ExactFitp z q :=
    fun z q hq => hred G hmin z q hq
  set x := G.invFace2 y with hx
  have hy : y = G.face (G.face x) := (G.face_face_invFace2 y).symm
  have harity : G.arity x = G.arity x := rfl
  have hy9' : 8 < G.arity (G.edge (G.face (G.face x))) := by rw [← hy]; omega
  rw [hy, G.dbound1_eq harity]
  by_cases hrange : 5 ≤ G.arity x ∧ G.arity x ≤ 9
  · have hsrc : pickSourceDrules (G.arity x) theDrules
        = (druleFork Part.conversePart (G.arity x)).source :=
      ((druleFork Part.conversePart (G.arity x)).source_eq).symm
    rw [hsrc]
    obtain ⟨h5, h8⟩ := hrange
    interval_cases h : G.arity x
    · exact recv_bound hredp rfl hpenta h hy9' (by decide) (chkRecv5_ok)
    · exact recv_bound hredp rfl hpenta h hy9' (by decide) (chkRecv6_ok)
    · exact recv_bound hredp rfl hpenta h hy9' (by decide) (chkRecv7_ok)
    · exact recv_bound hredp rfl hpenta h hy9' (by decide) (chkRecv8_ok)
    · exact recv_bound hredp rfl hpenta h hy9' (by decide) (chkRecv9_ok)
  · rw [pickSourceDrules_eq_nil hrange, dbound1]
    simp

/-- A uniform bound on a sum over a list. -/
private theorem sum_map_le_const' {α : Type*} {l : List α} {f : α → ℤ} {c : ℤ}
    (h : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih fun b hb => h b (List.mem_cons_of_mem a hb)
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    linarith

/-- A bound on the charge crossing into faces of arity at least 12 bounds the
arity of a positively charged face below 12. -/
theorem dscore_cap_recv {m : ℕ} (hplain : G.Plain)
    (hm : ∀ y : D, 12 ≤ G.arity (G.edge y) → G.dscore1 y ≤ m) {x : D}
    (hx : 0 < G.dscore x) (hd : 59 < (10 - (m : ℤ)) * 12) : G.arity x < 12 := by
  rcases Nat.lt_or_ge (G.arity x) 12 with h | h
  · exact h
  exfalso
  have h10 : (0 : ℤ) < 10 - m := by
    rcases lt_or_ge (0 : ℤ) (10 - m) with h10 | h10
    · exact h10
    · exact absurd hd (not_lt.mpr (le_trans
        (mul_nonpos_of_nonpos_of_nonneg h10 (by norm_num)) (by norm_num)))
  have hsum : ((orbitList G.face x).map G.dscore2).sum ≤ (G.arity x : ℤ) * m := by
    have hb : ∀ a ∈ orbitList G.face x, G.dscore2 a ≤ (m : ℤ) := by
      intro a ha
      have ha12 : 12 ≤ G.arity (G.edge (G.edge a)) := by
        rw [hplain.edge_edge, ← G.arity_cface (mem_orbitList.mp ha)]; exact h
      have h1 : (G.dscore1 (G.edge a) : ℤ) ≤ m := Int.ofNat_le.mpr (hm _ ha12)
      have h2 : (0 : ℤ) ≤ (G.dscore1 a : ℤ) := Int.natCast_nonneg _
      rw [dscore2]
      omega
    have hlen := sum_map_le_const' hb
    rwa [G.length_orbitList_face] at hlen
  have hmul : (10 - (m : ℤ)) * 12 ≤ (10 - (m : ℤ)) * (G.arity x : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast h) h10.le
  have hexp : (10 - (m : ℤ)) * (G.arity x : ℤ)
      = 10 * (G.arity x : ℤ) - (G.arity x : ℤ) * m := by ring
  rw [dscore] at hx
  linarith

/-- **Unavoidability**: no hypermap is a minimal counter-example. -/
theorem not_minimalCounterExample (hred : RedpartSound theRedpart)
    (e5 : ExcludedArity (RedpartSound theRedpart) 5)
    (e6 : ExcludedArity (RedpartSound theRedpart) 6)
    (e7 : ExcludedArity (RedpartSound theRedpart) 7)
    (e8 : ExcludedArity (RedpartSound theRedpart) 8)
    (e9 : ExcludedArity (RedpartSound theRedpart) 9)
    (e10 : ExcludedArity (RedpartSound theRedpart) 10)
    (e11 : ExcludedArity (RedpartSound theRedpart) 11) :
    ¬ G.MinimalCounterExample := by
  intro hmin
  have hgeo : G.PlanarPlainCubicConnected :=
    ⟨⟨⟨hmin.plain, hmin.cubic⟩, hmin.connected⟩, hmin.planar⟩
  obtain ⟨x, hx⟩ := G.posz_dscore hgeo
  have hvalid : ValidHub G x := ⟨hmin, hmin.pentagonal, hx⟩
  -- the arity of a positively charged face is between five and eleven
  have hlo : 5 ≤ G.arity x := hmin.pentagonal x
  have hhi : G.arity x < 12 :=
    G.dscore_cap_recv hmin.plain
      (fun y hy => dscore1_le_five hred hmin y (by omega)) hx (by norm_num)
  -- and each of the seven presentations rules out one value
  interval_cases h : G.arity x
  · exact e5 hred G x hvalid h
  · exact e6 hred G x hvalid h
  · exact e7 hred G x hvalid h
  · exact e8 hred G x hvalid h
  · exact e9 hred G x hvalid h
  · exact e10 hred G x hvalid h
  · exact e11 hred G x hvalid h

end Hypermap

end FourColor

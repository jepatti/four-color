-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.HubCap

/-!
# Hubcaps: ruling out a part by discharging

A *hubcap* is a set of constraints on the net charge transferred across the
edges around a hub.  Checking a hubcap against a part combines the two halves
of the proof: the discharge rules bound each transfer, and the reducibility
check rules out the parts in which a transfer could be too large.  If every
edge around the hub is covered by a constraint, and the constraints add up to
at most the hub's initial charge, then no dart of a minimal counterexample can
fit the part.

The reducibility check is a parameter `redp` here — it is `redpart` of
`FourColor.RedPart`, but the two halves are only tied together in the
presentation scripts, and keeping it abstract avoids a recursion between the
two files, exactly as in the reference.

## Main definitions

* `Hubcap` — the constraints, as a compressed list.
* `checkDbound1L`, `checkDbound2L`, `check2Dbound2L` — the bound checks for one
  source, one target and two target edges.
* `hubcapCover`, `hubcapFitL` — the two halves of the hubcap check.

## Main results

* `Hypermap.checkDbound1_le`, `Hypermap.checkDbound2_le`,
  `Hypermap.check2Dbound2_le` — the checks bound the transfers.
* `Hypermap.not_exactFitp_of_hubcap` — a part passing a covering hubcap check
  fits no positively charged dart.
-/

namespace FourColor.L

open FourColor FourColor.Hypermap

/-- a source list and a target list of rules for one hub arity, with no tie to `theDrules` -/
structure RuleLists (nhub : ℕ) where
  source : List Part
  target : List Part

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D}

end Hypermap

/-! ### Bounding the number of source rules that apply -/

/-- At most `ns` of the source rules of `rf` apply at a dart fitting `p`. -/
def checkDbound1L {nhub : ℕ} (redp : Part → Bool)
    (rf : RuleLists nhub) (p : Part) (ns : ℕ) : Bool :=
  checkDbound1Rec redp (rf.source.length + 1) p rf.source ns

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D} {redp : Part → Bool}

omit [Finite D] in
/-- At most `ns` source rules apply at a dart that fits `p` exactly. -/
theorem checkDbound1_leL {nhub : ℕ} {rf : RuleLists nhub}
    (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q) {x : D} {p : Part}
    {ns : ℕ} (hfit : G.ExactFitp x p) (h : checkDbound1L redp rf p ns = true) :
    G.dbound1 rf.source x ≤ ns :=
  checkDbound1Rec_le hredp _ ns _ p x hfit h

end Hypermap

/-! ### Excluded rules -/

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D}

end Hypermap

/-! ### Bounding the net transfer across one edge -/

/-- The net charge transferred to a dart fitting `p` exactly is at most `b`. -/
def checkDbound2L {nhub : ℕ} (redp : Part → Bool)
    (rf : RuleLists nhub) (p : Part) (b : ℤ) : Bool :=
  let sdt := sortDrules p rf.target
  let sds := sortDrules p rf.source
  match (sds.nbForced : ℤ) - sdt.nbForced + b with
  | .ofNat nt =>
      checkDbound2Rec redp (sdt.straddling.length + 2) p sdt.straddling sds.straddling [] nt
  | .negSucc _ => false

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D} {redp : Part → Bool}

omit [Finite D] in
/-- The net charge transferred to a dart fitting `p` exactly is at most `b`. -/
theorem checkDbound2_leL {nhub : ℕ} {rf : RuleLists nhub}
    (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q) {x : D} {p : Part}
    {b : ℤ} (hfit : G.ExactFitp x p) (h : checkDbound2L redp rf p b = true) :
    G.dbound2 rf.target rf.source x ≤ b := by
  rw [checkDbound2L] at h
  have hsortt := G.sort_dbound1_eq hfit.2 rf.target
  have hsorts := G.sort_dbound1_eq hfit.2 rf.source
  set sdt := sortDrules p rf.target
  set sds := sortDrules p rf.source
  rcases hnt : (sds.nbForced : ℤ) - sdt.nbForced + b with nt | nt
  · rw [hnt] at h
    have hle := checkDbound2Rec_le hredp _ nt sdt.straddling sds.straddling [] p x
      (by simp [dbound1]) hfit h
    rw [dbound2, hsortt, hsorts]
    rw [Int.ofNat_eq_natCast] at hnt
    push_cast
    omega
  · rw [hnt] at h
    simp at h

end Hypermap

/-! ### Bounding the sum of the net transfers across two edges -/

/-- The sum of the net charges transferred to a dart fitting `p` exactly and to
the dart `i` faces along is at most `b`. -/
def check2Dbound2L {nhub : ℕ} (redp : Part → Bool)
    (rf : RuleLists nhub) (p : Part) (i : ℕ) (b : ℤ) : Bool :=
  match ((sortDrules p rf.source).nbForced + (sortDrules (p.rot i) rf.source).nbForced : ℤ)
      - ((sortDrules p rf.target).nbForced + (sortDrules (p.rot i) rf.target).nbForced) + b with
  | .ofNat nt =>
      check2Dbound2Rec nhub redp
        ((sortDrules p rf.target).straddling.length
          + ((sortDrules (p.rot i) rf.target).straddling.length + 3))
        (DSide.refine ⟨p, rf.target, rf.source, []⟩ p)
        (DSide.refine ⟨p.rot i, rf.target, rf.source, []⟩ (p.rot i)) i nt
  | .negSucc _ => false

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D} {redp : Part → Bool}

/-- The sum of the net charges transferred to a dart fitting `p` exactly and to
the dart `i` faces along is at most `b`. -/
theorem check2Dbound2_leL {nhub : ℕ} {rf : RuleLists nhub}
    (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q) {x : D} {p : Part}
    {i : ℕ} {b : ℤ} (hx : G.arity x = nhub) (hfit : G.ExactFitp x p) (hi : i ≤ nhub)
    (h : check2Dbound2L redp rf p i b = true) :
    G.dbound2 rf.target rf.source x + G.dbound2 rf.target rf.source (G.face^[i] x) ≤ b := by
  have hsize : i ≤ p.size := by rw [← hfit.1, hx]; exact hi
  have hfit₂ : G.ExactFitp (G.face^[i] x) (p.rot i) := (G.exact_fitp_rot hsize x).mp hfit
  have hsT₁ := G.sort_dbound1_eq hfit.2 rf.target
  have hsS₁ := G.sort_dbound1_eq hfit.2 rf.source
  have hsT₂ := G.sort_dbound1_eq hfit₂.2 rf.target
  have hsS₂ := G.sort_dbound1_eq hfit₂.2 rf.source
  rw [check2Dbound2L] at h
  rcases hnt : ((sortDrules p rf.source).nbForced
      + (sortDrules (p.rot i) rf.source).nbForced : ℤ)
      - ((sortDrules p rf.target).nbForced + (sortDrules (p.rot i) rf.target).nbForced)
      + b with nt | nt
  · rw [hnt] at h
    have hrec := check2Dbound2Rec_le hredp _ nt i
      (DSide.refine ⟨p, rf.target, rf.source, []⟩ p)
      (DSide.refine ⟨p.rot i, rf.target, rf.source, []⟩ (p.rot i)) x hx hi
      (by simp [DSide.refine, dbound1]) (by simpa [DSide.refine] using hfit)
      (by simp [DSide.refine, dbound1]) (by simpa [DSide.refine] using hfit₂) h
    simp only [DSide.refine] at hrec
    rw [dbound2, dbound2]
    rw [Int.ofNat_eq_natCast] at hnt
    omega
  · rw [hnt] at h
    simp at h

end Hypermap

/-! ### Covering the hub

A hubcap is only useful if its constraints cover every edge around the hub, and
if the bounds they impose add up to at most the hub's initial charge.  The
cover is checked by tallying how often each index occurs.
-/

/-! ### Rotating a part to a constraint -/

/-- Every constraint of the hubcap holds for a dart fitting `p`. -/
def hubcapFitL {nhub : ℕ} (redp : Part → Bool)
    (rf : RuleLists nhub) (p : Part) : Hubcap → Bool
  | .nil => true
  | .one j b hc => checkDbound2L redp rf (hubcapRot nhub j p) b && hubcapFitL redp rf p hc
  | .two j₁ j₂ b hc =>
      check2Dbound2L redp rf (hubcapRot nhub j₁ p) (hubSubn nhub j₂ j₁) b &&
        hubcapFitL redp rf p hc

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D}

end Hypermap

/-! ### The weighted total transfer -/

namespace Hypermap

variable {D : Type*} [Finite D] (G : Hypermap D)

variable {G}

variable {redp : Part → Bool}

/-- The hubcap check bounds the weighted total transfer around the hub. -/
theorem hubcapCoverRec_leL {nhub : ℕ} {rf : RuleLists nhub}
    (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q)
    {x : D} {p : Part} {v : List ℕ} (hx : G.arity x = nhub) (h2 : 2 ≤ nhub)
    (hfit : G.ExactFitp x p) (hvlen : v.length = nhub) :
    ∀ (hc : Hubcap) (b : ℤ), hubcapCoverRec v b hc = true → hubcapFitL redp rf p hc = true →
      (∀ k, (tallyHubcap hc).getD k 0 ≤ v.getD k 0) →
      b ≤ - G.sumDb2 rf.target rf.source nhub v (tallyHubcap hc) (G.invFace2 x) := by
  have hx₁ : G.arity (G.invFace2 x) = nhub := by
    rw [invFace2_eq_iterate G x (by omega), G.arity_iterate_face, hx]
  -- an index outside the hub is never tallied
  have hout : ∀ k, nhub ≤ k → v.getD k 0 = 0 := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  intro hc
  induction hc with
  | nil =>
    intro b hcov _ _
    have hb : ¬ (0 < b) := by simpa [hubcapCoverRec] using hcov
    have hzero : G.sumDb2 rf.target rf.source nhub v (tallyHubcap .nil) (G.invFace2 x) = 0 := by
      simp [sumDb2, tallyHubcap, hubWeight]
    rw [hzero]
    omega
  | one i b' hc ih =>
    intro b hcov hfitc hvb
    rw [hubcapCoverRec, Bool.and_eq_true] at hcov
    rw [hubcapFitL, Bool.and_eq_true] at hfitc
    obtain ⟨hvi, hcov⟩ := hcov
    obtain ⟨hb', hfitc⟩ := hfitc
    have hvi1 : v.getD i 0 = 1 := by simpa using hvi
    have hi : i < nhub := by
      by_contra hi
      rw [hout i (by omega)] at hvi1
      omega
    have hvb' : ∀ k, (tallyHubcap hc).getD k 0 ≤ v.getD k 0 := by
      intro k
      have := hvb k
      rw [tallyHubcap, getD_incrNth] at this
      omega
    have hle : (tallyHubcap hc).getD i 0 + 1 ≤ v.getD i 0 := by
      have h := hvb i
      rw [tallyHubcap, getD_incrNth] at h
      simpa using h
    have hstep := G.sumDb2_incrNth (rt := rf.target) (rs := rf.source) (x := G.invFace2 x)
      hi hle (by omega)
    have hd := checkDbound2_leL hredp
      (exactFitp_hubcapRot hx h2 hi hfit) hb'
    have hih := ih (2 * b' + b) hcov hfitc hvb'
    rw [tallyHubcap, hstep, hvi1]
    norm_num
    linarith
  | two i j b' hc ih =>
    intro b hcov hfitc hvb
    rw [hubcapCoverRec, Bool.and_eq_true, Bool.and_eq_true] at hcov
    rw [hubcapFitL, Bool.and_eq_true] at hfitc
    obtain ⟨⟨hvij, hv2⟩, hcov⟩ := hcov
    obtain ⟨hb', hfitc⟩ := hfitc
    have hvij' : v.getD i 0 = v.getD j 0 := by simpa using hvij
    have hv2' : v.getD i 0 ≤ 2 := by simpa using hv2
    -- both indices are tallied, hence inside the hub
    have hvb1 : ∀ k, (incrNth (tallyHubcap hc) i).getD k 0 ≤ v.getD k 0 := by
      intro k
      have := hvb k
      rw [tallyHubcap, getD_incrNth] at this
      omega
    have hvb' : ∀ k, (tallyHubcap hc).getD k 0 ≤ v.getD k 0 := by
      intro k
      have := hvb1 k
      rw [getD_incrNth] at this
      omega
    have hlei : (tallyHubcap hc).getD i 0 + 1 ≤ v.getD i 0 := by
      have h := hvb1 i
      rw [getD_incrNth] at h
      simpa using h
    have hlej : (incrNth (tallyHubcap hc) i).getD j 0 + 1 ≤ v.getD j 0 := by
      have h := hvb j
      rw [tallyHubcap, getD_incrNth] at h
      simpa using h
    have hi : i < nhub := by
      by_contra hi
      rw [hout i (by omega)] at hlei
      omega
    have hj : j < nhub := by
      by_contra hj
      rw [hout j (by omega)] at hlej
      omega
    have hstepj := G.sumDb2_incrNth (rt := rf.target) (rs := rf.source) (x := G.invFace2 x)
      hj hlej (by omega)
    have hstepi := G.sumDb2_incrNth (rt := rf.target) (rs := rf.source) (x := G.invFace2 x)
      hi hlei hv2'
    -- the two transfers the constraint bounds
    have hd := check2Dbound2_leL hredp (x := G.face^[i] (G.invFace2 x))
      (by rw [G.arity_iterate_face, hx₁]) (exactFitp_hubcapRot hx h2 hi hfit)
      (hubSubn_le hj) hb'
    rw [iterate_hubSubn hi (G.invFace2 x) hx₁] at hd
    have hih := ih _ hcov hfitc hvb'
    rw [tallyHubcap, hstepj, hstepi, ← hvij']
    by_cases hv1 : v.getD i 0 = 1
    · rw [hv1] at hih ⊢
      norm_num at hih ⊢
      linarith
    · simp only [hv1, ite_false] at hih ⊢
      linarith

end Hypermap

end FourColor.L

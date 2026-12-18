-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Present

/-!
# Hubcap facts: proving a transfer bound once and inheriting it

A hubcap check re-proves, at every leaf of a presentation, a bound on the net
charge crossing each spoke (or pair of spokes) of the hub.  Most of those bounds
do not depend on the splits made near the leaf: they already hold on a much
larger ancestor part.  This file separates the two halves of the hubcap step:

* a **fact** is a transfer bound proved once, for every hub fitting a part `q`
  (`Hypermap.fact_one`, `Hypermap.fact_two`, from the reference's own checks);
* a **hubcap by facts** closes a part `p` from bounds that hold on the map
  (`Hypermap.HubcapHolds`), whichever larger parts they were proved on
  (`succeed_by_facts`); `exactFitp_of_subset` carries a fit of `p` to any part
  containing it.

Nothing here looks at the rule list: the lemmas are stated for an arbitrary
`DruleFork`, so they serve the reference's rules and any extended list alike.
-/

namespace FourColor

namespace Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D}

/-- The constraints of a hubcap read on the map, at the darts around `x₁`. -/
def HubcapHolds (G : Hypermap D) (rt rs : List Part) (x₁ : D) : Hubcap → Prop
  | .nil => True
  | .one j b hc => G.dbound2 rt rs (G.face^[j] x₁) ≤ b ∧ HubcapHolds G rt rs x₁ hc
  | .two i j b hc =>
      G.dbound2 rt rs (G.face^[i] x₁) + G.dbound2 rt rs (G.face^[j] x₁) ≤ b ∧
        HubcapHolds G rt rs x₁ hc

omit [Finite D] in
/-- A fit of a part is a fit of every part that contains it. -/
theorem exactFitp_of_subset {x : D} {p q : Part} (hsz : p.size = q.size)
    (hcmp : p.cmp q = .subset) (hfit : G.ExactFitp x p) : G.ExactFitp x q :=
  ⟨by rw [hfit.1, hsz], G.fitp_cmp_subset p q x hcmp hfit.2⟩

variable {redp : Part → Bool}

/-- A one-spoke fact: the reference's check on a part `q` bounds the transfer at
index `j` for every hub that fits `q`. -/
theorem fact_one {conv : Part → PRange × Part} {nhub : ℕ} {rf : DruleFork conv nhub}
    (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q)
    {x : D} {q : Part} {j : ℕ} {b : ℤ} (hx : G.arity x = nhub) (h2 : 2 ≤ nhub) (hj : j < nhub)
    (hfit : G.ExactFitp x q) (h : checkDbound2 redp rf (hubcapRot nhub j q) b = true) :
    G.dbound2 rf.target rf.source (G.face^[j] (G.invFace2 x)) ≤ b :=
  checkDbound2_le hredp (exactFitp_hubcapRot hx h2 hj hfit) h

/-- A two-spoke fact: the reference's dual check on a part `q` bounds the sum of
the transfers at indices `i` and `j` for every hub that fits `q`. -/
theorem fact_two {conv : Part → PRange × Part} {nhub : ℕ} {rf : DruleFork conv nhub}
    (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q)
    {x : D} {q : Part} {i j : ℕ} {b : ℤ} (hx : G.arity x = nhub) (h2 : 2 ≤ nhub)
    (hi : i < nhub) (hj : j < nhub) (hfit : G.ExactFitp x q)
    (h : check2Dbound2 redp rf (hubcapRot nhub i q) (hubSubn nhub j i) b = true) :
    G.dbound2 rf.target rf.source (G.face^[i] (G.invFace2 x))
      + G.dbound2 rf.target rf.source (G.face^[j] (G.invFace2 x)) ≤ b := by
  have hx₁ : G.arity (G.invFace2 x) = nhub := by
    rw [invFace2_eq_iterate G x (by omega), G.arity_iterate_face, hx]
  have hd := check2Dbound2_le hredp (x := G.face^[i] (G.invFace2 x))
    (by rw [G.arity_iterate_face, hx₁]) (exactFitp_hubcapRot hx h2 hi hfit) (hubSubn_le hj) h
  rwa [iterate_hubSubn hi (G.invFace2 x) hx₁] at hd

/-- The reference's hubcap check gives the constraints on the map. -/
theorem hubcapHolds_of_fit {conv : Part → PRange × Part} {nhub : ℕ} {rf : DruleFork conv nhub}
    (hredp : ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q)
    {x : D} {p : Part} (hx : G.arity x = nhub) (h2 : 2 ≤ nhub) (hfit : G.ExactFitp x p)
    (v : List ℕ) (hvlen : v.length = nhub) :
    ∀ hc : Hubcap, (∀ k, (tallyHubcap hc).getD k 0 ≤ v.getD k 0) →
      hubcapFit redp rf p hc = true →
      HubcapHolds G rf.target rf.source (G.invFace2 x) hc := by
  have hout : ∀ k, nhub ≤ k → v.getD k 0 = 0 := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  intro hc
  induction hc with
  | nil => intro _ _; trivial
  | one i b hc ih =>
    intro hvb hf
    rw [hubcapFit, Bool.and_eq_true] at hf
    have hi : i < nhub := by
      by_contra hi
      have := hvb i
      rw [tallyHubcap, getD_incrNth, hout i (by omega)] at this
      simp at this
    refine ⟨fact_one hredp hx h2 hi hfit hf.1, ih (fun k => ?_) hf.2⟩
    have := hvb k
    rw [tallyHubcap, getD_incrNth] at this
    omega
  | two i j b hc ih =>
    intro hvb hf
    rw [hubcapFit, Bool.and_eq_true] at hf
    have hvb1 : ∀ k, (incrNth (tallyHubcap hc) i).getD k 0 ≤ v.getD k 0 := by
      intro k
      have := hvb k
      rw [tallyHubcap, getD_incrNth] at this
      omega
    have hi : i < nhub := by
      by_contra hi
      have := hvb1 i
      rw [getD_incrNth, hout i (by omega)] at this
      simp at this
    have hj : j < nhub := by
      by_contra hj
      have := hvb j
      rw [tallyHubcap, getD_incrNth, hout j (by omega)] at this
      simp at this
    refine ⟨fact_two hredp hx h2 hi hj hfit hf.1, ih (fun k => ?_) hf.2⟩
    have := hvb1 k
    rw [getD_incrNth] at this
    omega

omit [Finite D] in
/-- Constraints that hold on the map bound the weighted total transfer around
the hub: `hubcapCoverRec_le` with the checks replaced by what they prove. -/
theorem hubcapCoverRec_le_holds {rt rs : List Part} {nhub : ℕ} {x₁ : D} {v : List ℕ}
    (hvlen : v.length = nhub) :
    ∀ (hc : Hubcap) (b : ℤ), hubcapCoverRec v b hc = true → HubcapHolds G rt rs x₁ hc →
      (∀ k, (tallyHubcap hc).getD k 0 ≤ v.getD k 0) →
      b ≤ - G.sumDb2 rt rs nhub v (tallyHubcap hc) x₁ := by
  have hout : ∀ k, nhub ≤ k → v.getD k 0 = 0 := by
    intro k hk
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl
  intro hc
  induction hc with
  | nil =>
    intro b hcov _ _
    have hb : ¬ (0 < b) := by simpa [hubcapCoverRec] using hcov
    have hzero : G.sumDb2 rt rs nhub v (tallyHubcap .nil) x₁ = 0 := by
      simp [sumDb2, tallyHubcap, hubWeight]
    rw [hzero]
    omega
  | one i b' hc ih =>
    intro b hcov hh hvb
    rw [hubcapCoverRec, Bool.and_eq_true] at hcov
    obtain ⟨hvi, hcov⟩ := hcov
    obtain ⟨hd, hh⟩ := hh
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
    have hstep := G.sumDb2_incrNth (rt := rt) (rs := rs) (x := x₁) hi hle (by omega)
    have hih := ih (2 * b' + b) hcov hh hvb'
    rw [tallyHubcap, hstep, hvi1]
    norm_num
    linarith
  | two i j b' hc ih =>
    intro b hcov hh hvb
    rw [hubcapCoverRec, Bool.and_eq_true, Bool.and_eq_true] at hcov
    obtain ⟨⟨hvij, hv2⟩, hcov⟩ := hcov
    obtain ⟨hd, hh⟩ := hh
    have hvij' : v.getD i 0 = v.getD j 0 := by simpa using hvij
    have hv2' : v.getD i 0 ≤ 2 := by simpa using hv2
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
    have hstepj := G.sumDb2_incrNth (rt := rt) (rs := rs) (x := x₁) hj hlej (by omega)
    have hstepi := G.sumDb2_incrNth (rt := rt) (rs := rs) (x := x₁) hi hlei hv2'
    have hih := ih _ hcov hh hvb'
    rw [tallyHubcap, hstepj, hstepi, ← hvij']
    by_cases hv1 : v.getD i 0 = 1
    · rw [hv1] at hih ⊢
      norm_num at hih ⊢
      linarith
    · simp only [hv1, ite_false] at hih ⊢
      linarith

/-- A covering hubcap whose constraints hold on the map leaves no positive
charge on the hub: `not_exactFitp_of_hubcap` without the checks. -/
theorem not_pos_of_hubcapHolds {conv : Part → PRange × Part} {nhub : ℕ}
    {rf : DruleFork conv nhub} (hplain : G.Plain) (hconv : G.ConverseSpec conv)
    {x : D} {hc : Hubcap} (hx : G.arity x = nhub) (h2 : 2 ≤ nhub)
    (hcover : hubcapCover nhub hc = true)
    (hh : HubcapHolds G rf.target rf.source (G.invFace2 x) hc) : ¬ 0 < G.dscore x := by
  intro hpos
  set v := tallyHubcap hc with hv
  rw [hubcapCover, Bool.and_eq_true, Bool.and_eq_true] at hcover
  obtain ⟨⟨hvlen, hv0⟩, hcov⟩ := hcover
  have hvlen' : v.length = nhub := by simpa using hvlen
  have hvpos : ∀ k, k < nhub → 1 ≤ v.getD k 0 := by
    intro k hk
    have hk' : k < v.length := by omega
    have hmem : v[k] ∈ v := List.getElem_mem hk'
    have hne : v[k] ≠ 0 := by
      intro h0
      rw [h0] at hmem
      have hcontains : v.contains 0 = true := List.contains_iff_mem.mpr hmem
      rw [hcontains] at hv0
      simp at hv0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
    omega
  have hx₁ : G.arity (G.invFace2 x) = nhub := by
    rw [invFace2_eq_iterate G x (by omega), G.arity_iterate_face, hx]
  have hbound := hubcapCoverRec_le_holds (G := G) hvlen' hc _ hcov hh (fun _ => le_rfl)
  have hfull : G.sumDb2 rf.target rf.source nhub v v (G.invFace2 x)
      = 2 * ∑ i ∈ Finset.range nhub, G.dbound2 rf.target rf.source (G.face^[i] (G.invFace2 x)) := by
    rw [sumDb2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := hvpos k (Finset.mem_range.mp hk)
    have hw : hubWeight (v.getD k 0) (v.getD k 0) = 2 := by
      unfold hubWeight
      split_ifs <;> omega
    rw [hw]
    push_cast
    ring
  have hposx₁ : 0 < G.dscore (G.invFace2 x) := by
    have hcf : G.CFace x (G.invFace2 x) := by
      rw [invFace2_eq_iterate G x (by omega)]
      exact ⟨(G.arity x - 2 : ℕ), by simp [Equiv.Perm.coe_pow]⟩
    rwa [← G.dscore_cface hcf]
  have hcap := G.dscore_cap2 hplain hconv hx₁ hposx₁
  rw [sum_orbitList_face, hx₁] at hcap
  rw [← rf.target_eq, ← rf.source_eq] at hcap
  rw [hfull] at hbound
  omega

end Hypermap

open Hypermap

/-! ### The presentation steps -/

/-- The transfer at index `j`, counted with the rule lists `rt` (in) and `rs`
(out), is at most `b` at every hub fitting `q`. -/
def Fact1 (rt rs : List Part) (q : Part) (j : ℕ) (b : ℤ) : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), ValidHub G x → G.ExactFitp x q →
    G.dbound2 rt rs (G.face^[j] (G.invFace2 x)) ≤ b

/-- The transfers at indices `i` and `j` add up to at most `b` at every hub
fitting `q`. -/
def Fact2 (rt rs : List Part) (q : Part) (i j : ℕ) (b : ℤ) : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D) (x : D), ValidHub G x → G.ExactFitp x q →
    G.dbound2 rt rs (G.face^[i] (G.invFace2 x)) + G.dbound2 rt rs (G.face^[j] (G.invFace2 x)) ≤ b

/-- A one-spoke fact from the reference's check, run once on the part `q`. -/
theorem fact1_of_check {redp : Part → Bool} (hredp : RedpartSound redp)
    {conv : Part → PRange × Part} {n : ℕ} (rf : DruleFork conv n) {q : Part} {j : ℕ} {b : ℤ}
    (hsz : q.size = n) (h2 : 2 ≤ n) (hj : j < n)
    (h : checkDbound2 redp rf (hubcapRot n j q) b = true) :
    Fact1 rf.target rf.source q j b := fun G x hx hfit =>
  fact_one (fun y r hr => hredp G hx.mce y r hr) (by rw [hfit.1, hsz]) h2 hj hfit h

/-- A two-spoke fact from the reference's dual check, run once on the part `q`. -/
theorem fact2_of_check {redp : Part → Bool} (hredp : RedpartSound redp)
    {conv : Part → PRange × Part} {n : ℕ} (rf : DruleFork conv n) {q : Part} {i j : ℕ} {b : ℤ}
    (hsz : q.size = n) (h2 : 2 ≤ n) (hi : i < n) (hj : j < n)
    (h : check2Dbound2 redp rf (hubcapRot n i q) (hubSubn n j i) b = true) :
    Fact2 rf.target rf.source q i j b := fun G x hx hfit =>
  fact_two (fun y r hr => hredp G hx.mce y r hr) (by rw [hfit.1, hsz]) h2 hi hj hfit h

/-- A fact holds on every part inside the one it was proved on. -/
theorem Fact1.mono {rt rs : List Part} {q p : Part} {j : ℕ} {b : ℤ} (h : Fact1 rt rs q j b)
    (hsz : p.size = q.size) (hcmp : p.cmp q = .subset) : Fact1 rt rs p j b :=
  fun G x hx hfit => h G x hx (exactFitp_of_subset hsz hcmp hfit)

/-- A fact holds on every part inside the one it was proved on. -/
theorem Fact2.mono {rt rs : List Part} {q p : Part} {i j : ℕ} {b : ℤ} (h : Fact2 rt rs q i j b)
    (hsz : p.size = q.size) (hcmp : p.cmp q = .subset) : Fact2 rt rs p i j b :=
  fun G x hx hfit => h G x hx (exactFitp_of_subset hsz hcmp hfit)

/-- A weaker bound follows from a stronger one. -/
theorem Fact1.weaken {rt rs : List Part} {q : Part} {j : ℕ} {b b' : ℤ} (h : Fact1 rt rs q j b)
    (hb : b ≤ b') : Fact1 rt rs q j b' := fun G x hx hfit => le_trans (h G x hx hfit) hb

/-- A weaker bound follows from a stronger one. -/
theorem Fact2.weaken {rt rs : List Part} {q : Part} {i j : ℕ} {b b' : ℤ}
    (h : Fact2 rt rs q i j b) (hb : b ≤ b') : Fact2 rt rs q i j b' :=
  fun G x hx hfit => le_trans (h G x hx hfit) hb

/-- All the constraints of a hubcap are facts about the part `p`. -/
def HubFacts (rt rs : List Part) (p : Part) : Hubcap → Prop
  | .nil => True
  | .one j b hc => Fact1 rt rs p j b ∧ HubFacts rt rs p hc
  | .two i j b hc => Fact2 rt rs p i j b ∧ HubFacts rt rs p hc

/-- Facts about a part give its hubcap constraints on the map. -/
theorem hubcapHolds_of_facts {rt rs : List Part} {D : Type} [Finite D] {G : Hypermap D} {x : D}
    {p : Part} (hx : ValidHub G x) (hfit : G.ExactFitp x p) :
    ∀ hc : Hubcap, HubFacts rt rs p hc → HubcapHolds G rt rs (G.invFace2 x) hc
  | .nil, _ => trivial
  | .one _ _ hc, hf => ⟨hf.1 G x hx hfit, hubcapHolds_of_facts hx hfit hc hf.2⟩
  | .two _ _ _ hc, hf => ⟨hf.1 G x hx hfit, hubcapHolds_of_facts hx hfit hc hf.2⟩

/-- A `Hubcap` step from facts: a covering hubcap whose constraints are known
facts about the part closes the goal, with no check at the leaf. -/
theorem succeed_by_facts {n : ℕ} (rf : DruleFork Part.conversePart n) (hc : Hubcap)
    {p₀ p : Part} (hsz : p.size = n) (h2 : 2 ≤ n) (hcover : hubcapCover n hc = true)
    (hf : HubFacts rf.target rf.source p hc) : SucceedsIn p₀ p := by
  intro _ D _ G x hx hfit
  exact not_pos_of_hubcapHolds hx.mce.plain
    (converseSpec_conversePart hx.mce.plain hx.mce.cubic hx.pentagonal) (by rw [hfit.1, hsz]) h2
    hcover (hubcapHolds_of_facts hx hfit hc hf) hx.pos

end FourColor

import FourColorGeometry.PresentN
import FourColorGeometry.PresentRF
import FourColor.KeptTree
import FourColor.Birkhoff

/-!
# The native share rule, assembled

Given exclusions for every arity (port presentations at 5 and 6, native presentations at 7 and 8, receiver
presentations at 9 to 11) and a per-dart bound for receivers of arity at least 9 (at most five rules, the port's
and the donors, cross one border), no minimal counter-example exists: every face satisfies the native rule's
local facts, so `false_of_not_bad2` applies.
-/

namespace FourColor.NativeFinal

open FourColor FourColor.Hypermap

/-- at most five rules (port + donors) of a hub of arity `n` apply across a border into a face of arity ≥ 9 -/
def chkAll (Ds : List Part) (n : ℕ) : Bool :=
  let p := Part.splitPart .spoke 2 8 false (Part.free n)
  let sd := sortDrules p (pickSourceDrules n theDrules ++ pickSourceDrules n Ds)
  decide (sd.nbForced ≤ 5) &&
    checkDbound1Rec theRedpart (sd.straddling.length + 1) p sd.straddling (5 - sd.nbForced)

variable {D : Type} [Finite D] {G : Hypermap D}

theorem dcount_append (P : Part → Prop) (a b : List Part) : dcount P (a ++ b) = dcount P a + dcount P b := by
  simp [dcount, List.countP_append]

/-- the per-dart bound, from `chkAll` -/
theorem dcount_le_five (Ds : List Part) (hred : RedpartSound theRedpart) (hmin : G.MinimalCounterExample)
    (hchk : ∀ n, 5 ≤ n → n ≤ 9 → chkAll Ds n = true)
    (hnil : ∀ n, ¬ (5 ≤ n ∧ n ≤ 9) → pickSourceDrules n Ds = [])
    (y : D) (hy9 : 9 ≤ G.arity (G.edge y)) :
    dcount (G.ExactFitp (G.invFace2 y)) (theDrules ++ Ds) ≤ 5 := by
  have hpenta : G.Pentagonal := hmin.pentagonal
  have hredp : ∀ (z : D) (q : Part), theRedpart q = true → ¬ G.ExactFitp z q :=
    fun z q hq => hred G hmin z q hq
  set x := G.invFace2 y with hx
  have hy : y = G.face (G.face x) := (G.face_face_invFace2 y).symm
  have hy9' : 8 < G.arity (G.edge (G.face (G.face x))) := by rw [← hy]; omega
  set n := G.arity x with hn
  rw [dcount_append, ← L.Hypermap.dbound1_pickSource hn.symm theDrules, ← L.Hypermap.dbound1_pickSource hn.symm Ds,
    ← L.Hypermap.dbound1_append]
  by_cases hrange : 5 ≤ n ∧ n ≤ 9
  · have hc := hchk n hrange.1 hrange.2
    have hfit0 : G.ExactFitp x (Part.free n) := hn ▸ G.exact_fitp_free hpenta x
    have hgs : Part.GoodSplit .spoke 2 8 (Part.free n) := by
      obtain ⟨h5, h9⟩ := hrange
      interval_cases n <;> decide
    have hfit : G.ExactFitp x (Part.splitPart .spoke 2 8 false (Part.free n)) := by
      refine (G.exact_fitp_split hpenta .spoke 2 8 (Part.free n) hgs false x).mpr ⟨?_, hfit0⟩
      simpa [PRange.SplitCond, SubpartLoc.dart] using hy9'
    unfold chkAll at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    rw [G.sort_dbound1_eq hfit.2]
    have := checkDbound1Rec_le hredp _ _ _ _ x hfit hc.2
    omega
  · have h1 : pickSourceDrules n theDrules = [] := pickSourceDrules_eq_nil (by omega)
    rw [h1, hnil n hrange]
    simp [dbound1, dcount]

/-- **Big faces.** A face of arity at least 12 ends with `rscore ≤ 0`. -/
theorem rscore_nonpos_of_ge12 (Ds : List Part) (hred : RedpartSound theRedpart) (hmin : G.MinimalCounterExample)
    (hchk : ∀ n, 5 ≤ n → n ≤ 9 → chkAll Ds n = true)
    (hnil : ∀ n, ¬ (5 ≤ n ∧ n ≤ 9) → pickSourceDrules n Ds = [])
    (x : D) (h12 : 12 ≤ G.arity x) : G.rscore Ds x ≤ 0 := by
  have hplain : G.Plain := hmin.plain
  rw [rscore, dscore]
  have hbound : ∀ z ∈ orbitList G.face x, G.dscore2 z + (G.dsc1 Ds (G.edge z) : ℤ) ≤ 5 := by
    intro z hz
    have hza : G.arity z = G.arity x := (G.arity_cface (mem_orbitList.1 hz)).symm
    have hy9 : 9 ≤ G.arity (G.edge (G.edge z)) := by rw [hplain.edge_edge, hza]; omega
    have h := dcount_le_five Ds hred hmin hchk hnil (G.edge z) hy9
    rw [dcount_append] at h
    have h0 : (0 : ℤ) ≤ G.dscore1 z := by positivity
    simp only [dscore2, dscore1, dsc1] at h0 ⊢
    push_cast; omega
  have hsum : ((orbitList G.face x).map G.dscore2).sum + ((orbitList G.face x).map fun w => (G.dsc1 Ds (G.edge w) : ℤ)).sum
      ≤ 5 * (orbitList G.face x).length := by
    rw [← List.sum_map_add]
    have : ∀ (l : List D), (∀ z ∈ l, G.dscore2 z + (G.dsc1 Ds (G.edge z) : ℤ) ≤ 5) →
        (l.map fun z => G.dscore2 z + (G.dsc1 Ds (G.edge z) : ℤ)).sum ≤ 5 * l.length := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := hl a (by simp); have := ih (fun z hz => hl z (by simp [hz])); push_cast; omega
    exact this _ hbound
  have hlen : (orbitList G.face x).length = G.arity x := by simp [orbitList, arity]
  rw [hlen] at hsum
  omega

/-- **The native share rule closes the proof**, given the exclusions. -/
theorem not_minimalCounterExample_native (s : List Part) (hs : ∀ p ∈ s, 0 < p.size)
    (hred : RedpartSound theRedpart)
    (hsize : ∀ p ∈ symmetrizeDrules s, 7 ≤ p.size ∧ p.size ≤ 8)
    (htgt5 : pickTargetDrules Part.conversePart 5 (symmetrizeDrules s) = [])
    (htgt6 : pickTargetDrules Part.conversePart 6 (symmetrizeDrules s) = [])
    (hchk : ∀ n, 5 ≤ n → n ≤ 9 → chkAll (symmetrizeDrules s) n = true)
    (e5 : ExcludedArity (RedpartSound theRedpart) 5)
    (e6 : ExcludedArity (RedpartSound theRedpart) 6)
    (e7 : NativePres.ExcludedArity s (RedpartSound theRedpart) 7)
    (e8 : NativePres.ExcludedArity s (RedpartSound theRedpart) 8)
    (e9 : RecvPres.ExcludedArity s (RedpartSound theRedpart) 9)
    (e10 : NativePres.ExcludedArity s (RedpartSound theRedpart) 10)
    (e11 : NativePres.ExcludedArity s (RedpartSound theRedpart) 11) :
    ¬ G.MinimalCounterExample := by
  classical
  intro hmin
  set Ds := symmetrizeDrules s with hDs
  have hgeo : G.PlanarPlainCubicConnected :=
    ⟨⟨⟨hmin.plain, hmin.cubic⟩, hmin.connected⟩, hmin.planar⟩
  have : Fintype G.Face := Fintype.ofFinite _
  have hnil : ∀ n, ¬ (5 ≤ n ∧ n ≤ 9) → pickSourceDrules n Ds = [] := by
    intro n hn
    rw [pickSourceDrules, List.filter_eq_nil_iff]
    intro p hp h
    have := hsize p hp
    simp at h; omega
  -- no donor fits a face of arity other than 7 or 8
  have hout0 : ∀ x, ¬ (7 ≤ G.arity x ∧ G.arity x ≤ 8) → G.out Ds x = 0 := by
    intro x hx
    unfold out
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    have hza : G.arity z = G.arity x := (G.arity_cface (mem_orbitList.1 hz)).symm
    have : dcount (G.ExactFitp z) Ds = 0 := by
      unfold dcount
      rw [List.countP_eq_zero]
      intro p hp hfit
      have := hsize p hp
      have h2 := (of_decide_eq_true hfit).1
      omega
    simp [this]
  have hconv := converseSpec_conversePart hmin.plain hmin.cubic hmin.pentagonal
  have hinfl0 : ∀ x, G.inflow Ds x ≥ 0 := fun x => NativePres.inflow_nonneg' G Ds x
  refine false_of_not_bad2 hgeo Ds ?_
  intro x hbad
  have hlo : 5 ≤ G.arity x := hmin.pentagonal x
  have hre := rscore_eq (G := G) Ds x
  by_cases h12 : 12 ≤ G.arity x
  · have h := rscore_nonpos_of_ge12 Ds hred hmin hchk hnil x h12
    have := hout0 x (by omega); have := hinfl0 x
    rcases hbad with h' | h' <;> omega
  · have hval : NativePres.ValidHub s G x := ⟨hmin, hmin.pentagonal, hs, hbad⟩
    interval_cases h : G.arity x
    · -- arity 5: no donor reaches it, nothing leaves it
      have hin : G.inflow Ds x ≤ 0 := by
        have h3 := G.rscore_le hmin.plain hconv Ds x
        rw [h, htgt5] at h3
        simp [dbound1, dcount] at h3; omega
      have := hout0 x (by omega)
      have hpos : 0 < G.dscore x := by rcases hbad with h' | h' <;> omega
      exact e5 hred G x ⟨hmin, hmin.pentagonal, hpos⟩ h
    · have hin : G.inflow Ds x ≤ 0 := by
        have h3 := G.rscore_le hmin.plain hconv Ds x
        rw [h, htgt6] at h3
        simp [dbound1, dcount] at h3; omega
      have := hout0 x (by omega)
      have hpos : 0 < G.dscore x := by rcases hbad with h' | h' <;> omega
      exact e6 hred G x ⟨hmin, hmin.pentagonal, hpos⟩ h
    · exact e7 hred G x hval h
    · exact e8 hred G x hval h
    · have := hout0 x (by omega); have := hinfl0 x
      have hpos : 0 < G.rscore Ds x := by rcases hbad with h' | h' <;> omega
      exact e9 hred G x ⟨hmin, hmin.pentagonal, hs, hpos⟩ h
    · exact e10 hred G x hval h
    · exact e11 hred G x hval h

end FourColor.NativeFinal

import FourColorGeometry.ShareOpt
import FourColorGeometry.PresentS

/-!
# Receiver presentations for the native share rule

`rscore Ds x` = the phase-1 charge of the face of `x` plus the number of donor fits of `Ds` across its edges
(units it can receive in phase 2). A receiver presentation of arity `n` shows `rscore ≤ 0` at every hub of
arity `n`, with the port's four steps; the hubcap step uses the target list extended by the converses of `Ds`
(`recv_le_of_hubcap`). The load of a face (senders pointing at it) is bounded by its inflow, so a receiver with
`rscore ≤ 0` that receives at least one unit is negative and safe (`safe_of_rscore`).
-/

namespace FourColor.Hypermap

open FourColor FourColor.L.Hypermap Finset

variable {D : Type*} [Finite D] (G : Hypermap D)

/-- donors of `Ds` fitting exactly at the inverse-face² of `x` (the `dscore1` of the list `Ds`) -/
noncomputable def dsc1 (Ds : List Part) (x : D) : ℕ := dcount (G.ExactFitp (G.invFace2 x)) Ds

/-- the receiver score: charge plus possible inflow through `Ds` -/
noncomputable def rscore (Ds : List Part) (x : D) : ℤ :=
  G.dscore x + ((orbitList G.face x).map fun w => (G.dsc1 Ds (G.edge w) : ℤ)).sum

variable {G}

theorem rscore_cface (Ds : List Part) {x y : D} (h : G.CFace x y) : G.rscore Ds x = G.rscore Ds y := by
  rw [rscore, rscore, G.dscore_cface h, ((G.perm_orbitList h).map _).sum_eq]

/-- the inflow is bounded by the converse fits (port's converse, any donor list) -/
theorem rscore_le {conv : Part → PRange × Part} (hplain : G.Plain) (hconv : G.ConverseSpec conv)
    (Ds : List Part) (x : D) :
    G.rscore Ds x ≤ G.dscore x + ((orbitList G.face x).map fun z =>
      (G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z : ℤ)).sum := by
  rw [rscore]
  have : ((orbitList G.face x).map fun w => (G.dsc1 Ds (G.edge w) : ℤ)).sum
      = ((orbitList G.face x).map fun z => (G.dsc1 Ds (G.edge (G.face (G.face z))) : ℤ)).sum :=
    (G.sum_map_face_face x _).symm
  rw [this]
  have hle : ∀ z ∈ orbitList G.face x, (G.dsc1 Ds (G.edge (G.face (G.face z))) : ℤ)
      ≤ (G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z : ℤ) := by
    intro z hz
    have hzx : G.arity z = G.arity x := (G.arity_cface (mem_orbitList.1 hz)).symm
    exact_mod_cast dcount_le_dbound1_target hplain hconv hzx Ds
  have := List.sum_le_sum (l := orbitList G.face x) hle
  linarith

variable [Fintype G.Face] [DecidableEq G.Face]

/-- the load of a face is at most its inflow -/
theorem load_le_inflow (hplain : G.Plain) (Ds : List Part) (x : D) :
    ((G.load1 Ds (Quotient.mk _ x)).card : ℤ) ≤ G.rscore Ds x - G.dscore x := by
  classical
  rw [rscore, add_sub_cancel_left, ← G.sum_map_face_face x]
  let snd : D → D := fun z => G.invFace2 (G.edge (G.face (G.face z)))
  let Z : Finset D := (orbitList G.face x).toFinset
  have hex : ∀ s ∈ G.load1 Ds (Quotient.mk _ x), ∃ z ∈ Z, Quotient.mk _ (snd z) = s ∧
      1 ≤ dcount (G.ExactFitp (snd z)) Ds := by
    intro s hs
    simp only [load1, mem_filter, mem_univ, true_and] at hs
    obtain ⟨-, y, hy, hyr, d, hd, hfit⟩ := hs
    have hsz : snd (G.invFace2 (G.edge (G.face (G.face y)))) = y := by
      simp only [snd, G.face_face_invFace2, hplain.edge_edge, G.invFace2_face_face]
    refine ⟨G.invFace2 (G.edge (G.face (G.face y))), ?_, by rw [hsz, hy], ?_⟩
    · have hxr : G.CFace x (G.edge (G.face (G.face y))) := (Quotient.exact hyr).symm
      have hc : G.CFace (G.edge (G.face (G.face y))) (G.invFace2 (G.edge (G.face (G.face y)))) := by
        have := G.cface_face (G.invFace2 (G.edge (G.face (G.face y))))
        have h2 := G.cface_face (G.face (G.invFace2 (G.edge (G.face (G.face y)))))
        rw [G.face_face_invFace2] at h2
        exact (this.trans h2).symm
      simp only [Z, List.mem_toFinset, mem_orbitList]
      exact hxr.trans hc
    · rw [hsz]; unfold dcount
      exact List.countP_pos_iff.2 ⟨d, hd, by simpa using hfit⟩
  haveI : Nonempty D := ⟨x⟩
  choose! g hgZ hgs hgc using hex
  have hinj : Set.InjOn g ((G.load1 Ds (Quotient.mk _ x) : Finset G.Face) : Set G.Face) := by
    intro s hs s' hs' he
    have := hgs s hs; have := hgs s' hs'
    simp_all
  have himg : (G.load1 Ds (Quotient.mk _ x)).image g ⊆ Z.filter fun z => 1 ≤ dcount (G.ExactFitp (snd z)) Ds := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    exact mem_filter.2 ⟨hgZ s hs, hgc s hs⟩
  have hcard := card_le_card himg
  rw [card_image_of_injOn hinj] at hcard
  have hone : ∀ z ∈ Z, (if 1 ≤ dcount (G.ExactFitp (snd z)) Ds then (1 : ℤ) else 0)
      ≤ (G.dsc1 Ds (G.edge (G.face (G.face z))) : ℤ) := by
    intro z _
    split_ifs with h
    · exact_mod_cast h
    · exact_mod_cast Nat.zero_le _
  calc ((G.load1 Ds (Quotient.mk _ x)).card : ℤ)
      ≤ ((Z.filter fun z => 1 ≤ dcount (G.ExactFitp (snd z)) Ds).card : ℤ) := by exact_mod_cast hcard
    _ = ∑ z ∈ Z, (if 1 ≤ dcount (G.ExactFitp (snd z)) Ds then (1 : ℤ) else 0) := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
    _ ≤ ∑ z ∈ Z, (G.dsc1 Ds (G.edge (G.face (G.face z))) : ℤ) := sum_le_sum hone
    _ = _ := by rw [List.sum_toFinset _ (nodup_orbitList _ _)]

/-- a face that receives a unit and has `rscore ≤ 0` is a safe negative receiver -/
theorem safe_of_rscore (hplain : G.Plain) (Ds : List Part) (x : D) (hr : G.rscore Ds x ≤ 0)
    {q : G.Face} (hq : q ∈ G.load1 Ds (Quotient.mk _ x)) :
    G.fscore (Quotient.mk _ x) < 0 ∧
      ((G.load1 Ds (Quotient.mk _ x)).card : ℤ) ≤ - G.fscore (Quotient.mk _ x) := by
  have h := load_le_inflow hplain Ds x
  have h1 : (1 : ℤ) ≤ (G.load1 Ds (Quotient.mk _ x)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨q, hq⟩
  simp only [fscore_mk]; constructor <;> omega

section Mirror
variable {D : Type*} [Finite D] {G : Hypermap D}

theorem dsc1_mirror (hp : G.Plain) (hc : G.Cubic) (base : List Part) (hb : ∀ p ∈ base, 0 < p.size) (x : D) :
    G.mirror.dsc1 (symmetrizeDrules base) (G.face x) = G.dsc1 (symmetrizeDrules base) x := by
  rw [dsc1, dsc1, mirror_invFace2]
  have h := dcount_symmetrizeDrules_mirror hp hc (G.invFace2 x) base hb
  rw [iterate_five_invFace2] at h
  have h3 : G.face (G.face (G.face x)) = G.face^[3] x := rfl
  rw [h3]
  exact h

theorem rscore_mirror (hp : G.Plain) (hc : G.Cubic) (base : List Part) (hb : ∀ p ∈ base, 0 < p.size) (x : D) :
    G.mirror.rscore (symmetrizeDrules base) x = G.rscore (symmetrizeDrules base) x := by
  rw [rscore, rscore, dscore_mirror hp hc]
  congr 1
  rw [((perm_orbitList_mirror x).map _).sum_eq, ← sum_map_face x]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  change ((G.mirror.dsc1 (symmetrizeDrules base) (G.face (G.node (G.face y))) : ℕ) : ℤ)
    = (G.dsc1 (symmetrizeDrules base) (G.edge y) : ℤ)
  rw [hp.node_face, dsc1_mirror hp hc base hb]
end Mirror

end FourColor.Hypermap

import FourColorGeometry.NativeBad
import FourColorGeometry.TwoPhase

/-!
# The native share rule, multi-unit form: no matching needed

Rule: after the port's rules, every face of positive charge sends one unit along every donor fit on its boundary
(a donor of `Ds` fitting exactly at a dart `y` sends to the face across the edge at `face² y`).
`Bad2 Ds x` says the face of `x` breaks one of the two local facts:
* it is positive and has fewer donor fits than its charge (`out < dscore`), or
* it may receive (`inflow ≥ 1`) and charge plus all possible inflow is positive (`rscore > 0`).
If no face is bad, every face ends at charge `≤ 0`, against the total of 120 (`false_of_not_bad2`).
Faces may carry any positive charge; no Hall/matching argument is needed.
-/

namespace FourColor.Hypermap

open FourColor Finset

variable {D : Type*} [Finite D] (G : Hypermap D)

/-- the donor fits on the boundary of the face of `x` -/
noncomputable def out (Ds : List Part) (x : D) : ℤ :=
  ((orbitList G.face x).map fun z => (dcount (G.ExactFitp z) Ds : ℤ)).sum

def Bad2 (Ds : List Part) (x : D) : Prop :=
  (0 < G.dscore x ∧ G.out Ds x < G.dscore x) ∨ (1 ≤ G.inflow Ds x ∧ 0 < G.rscore Ds x)

variable {G}

theorem out_nonneg (Ds : List Part) (x : D) : 0 ≤ G.out Ds x := by
  unfold out
  exact List.sum_nonneg fun a ha => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 ha; positivity

theorem out_cface (Ds : List Part) {x y : D} (h : G.CFace x y) : G.out Ds x = G.out Ds y := by
  rw [out, out, ((G.perm_orbitList h).map _).sum_eq]

theorem bad2_cface (Ds : List Part) {x y : D} (h : G.CFace x y) : G.Bad2 Ds x ↔ G.Bad2 Ds y := by
  unfold Bad2
  rw [G.dscore_cface h, out_cface Ds h, inflow_cface Ds h, rscore_cface Ds h]

theorem out_mirror (hp : G.Plain) (hc : G.Cubic) (base : List Part) (hb : ∀ p ∈ base, 0 < p.size) (x : D) :
    G.mirror.out (symmetrizeDrules base) x = G.out (symmetrizeDrules base) x := by
  rw [out, out, ((perm_orbitList_mirror x).map _).sum_eq]
  have h5 : ∀ f : D → ℤ, ((orbitList G.face x).map fun y => f (G.face^[5] y)).sum
      = ((orbitList G.face x).map f).sum := by
    intro f
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [G.sum_map_face x (fun y => f (G.face (G.face (G.face (G.face y))))),
      G.sum_map_face x (fun y => f (G.face (G.face (G.face y)))),
      G.sum_map_face x (fun y => f (G.face (G.face y))),
      G.sum_map_face x (fun y => f (G.face y)), G.sum_map_face x f]
  rw [← h5]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  rw [dcount_symmetrizeDrules_mirror hp hc y base hb]

theorem bad2_mirror (hp : G.Plain) (hc : G.Cubic) (base : List Part) (hb : ∀ p ∈ base, 0 < p.size) (x : D) :
    G.mirror.Bad2 (symmetrizeDrules base) x ↔ G.Bad2 (symmetrizeDrules base) x := by
  unfold Bad2
  rw [dscore_mirror hp hc, out_mirror hp hc base hb, inflow_mirror hp hc base hb, rscore_mirror hp hc base hb]

/-- a sum over the darts of one face is the sum over its orbit list -/
theorem sum_fiber_face [Fintype D] [DecidableEq D] [DecidableEq G.Face] (g : D → ℤ) (x : D) :
    ∑ y ∈ univ.filter (fun y => (Quotient.mk _ y : G.Face) = Quotient.mk _ x), g y
      = ((orbitList G.face x).map g).sum := by
  rw [← List.sum_toFinset _ (nodup_orbitList _ _)]
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, mem_orbitList]
  constructor
  · intro h; exact (Quotient.exact h : G.face.SameCycle y x).symm
  · intro h; exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid G.face) h.symm

/-- **No bad face ⇒ contradiction** (multi-unit native rule). -/
theorem false_of_not_bad2 (hG : G.PlanarPlainCubicConnected) [Fintype G.Face] [DecidableEq G.Face]
    (Ds : List Part) (hnb : ∀ x, ¬ G.Bad2 Ds x) : False := by
  classical
  have hplain : G.Plain := hG.1.1.1
  have : Fintype D := Fintype.ofFinite D
  let mk : D → G.Face := fun y => Quotient.mk _ y
  let t : D → ℤ := fun y => if 0 < G.dscore y then (dcount (G.ExactFitp y) Ds : ℤ) else 0
  let rcv : D → D := fun y => G.edge (G.face (G.face y))
  let outF : G.Face → ℤ := fun q => ∑ y ∈ univ.filter (fun y => mk y = q), t y
  let inF : G.Face → ℤ := fun q => ∑ y ∈ univ.filter (fun y => mk (rcv y) = q), t y
  have hsum : ∑ q, (G.fscore q - outF q + inF q) = 120 := by
    rw [sum_add_distrib, sum_sub_distrib, G.sum_fscore hG]
    have h1 : ∑ q, outF q = ∑ y, t y := Finset.sum_fiberwise univ mk t
    have h2 : ∑ q, inF q = ∑ y, t y := Finset.sum_fiberwise univ (fun y => mk (rcv y)) t
    rw [h1, h2]; ring
  have ht0 : ∀ y, 0 ≤ t y := fun y => by
    simp only [t]; split_ifs <;> positivity
  have hle : ∀ q, G.fscore q - outF q + inF q ≤ 0 := by
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
    show G.fscore (mk x) - outF (mk x) + inF (mk x) ≤ 0
    have hf : G.fscore (mk x) = G.dscore x := rfl
    -- what leaves
    have hout : outF (mk x) = if 0 < G.dscore x then G.out Ds x else 0 := by
      simp only [outF, mk]
      rw [sum_fiber_face t x]
      have : ((orbitList G.face x).map t) = (orbitList G.face x).map fun z =>
          if 0 < G.dscore x then (dcount (G.ExactFitp z) Ds : ℤ) else 0 := by
        refine List.map_congr_left fun z hz => ?_
        simp only [t, G.dscore_cface (mem_orbitList.1 hz)]
      rw [this]
      split_ifs <;> simp [out]
    -- what arrives
    have hin0 : 0 ≤ inF (mk x) := sum_nonneg fun y _ => ht0 y
    have hin : inF (mk x) ≤ G.inflow Ds x := by
      have hre : inF (mk x) = ∑ w ∈ univ.filter (fun w => mk w = mk x), t (G.invFace2 (G.edge w)) := by
        refine Finset.sum_nbij' rcv (fun w => G.invFace2 (G.edge w)) ?_ ?_ ?_ ?_ ?_
        · intro y hy; simpa using hy
        · intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw ⊢
          simp only [rcv, G.face_face_invFace2, hplain.edge_edge]; exact hw
        · intro y _; simp [rcv, hplain.edge_edge]
        · intro w _; simp [rcv, hplain.edge_edge]
        · intro y _; simp [rcv, hplain.edge_edge]
      rw [hre, sum_fiber_face _ x, inflow]
      refine List.sum_le_sum fun w _ => ?_
      simp only [t, dsc1]
      split_ifs <;> simp
    rw [hf, hout]
    by_cases hI : 1 ≤ inF (mk x)
    · have hr : G.rscore Ds x ≤ 0 := by
        by_contra h; exact hnb x (Or.inr ⟨by omega, by omega⟩)
      rw [rscore_eq] at hr
      have := out_nonneg (G := G) Ds x
      split_ifs <;> omega
    · split_ifs with hp
      · have : G.dscore x ≤ G.out Ds x := by
          by_contra h; exact hnb x (Or.inl ⟨hp, by omega⟩)
        omega
      · omega
  have := Finset.sum_le_sum fun q (_ : q ∈ (univ : Finset G.Face)) => hle q
  rw [hsum] at this
  simp at this

end FourColor.Hypermap

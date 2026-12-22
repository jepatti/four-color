import FourColorGeometry.PresentR

/-!
# The native share rule: one predicate for all three local facts

`Bad Ds x` says the face of `x` breaks the native rule's local facts: charge above `1`, or exactly `1` without
a dart fitting a donor of `Ds`, or it receives some unit (`inflow ≥ 1`) while `rscore > 0`. If no hub is bad,
the share rule closes the proof (`false_of_not_bad`). `Bad` is invariant under turning round the face and under
mirroring (for a symmetrized donor list), so the port's presentation steps apply to it.
-/

namespace FourColor.Hypermap

open FourColor Finset

variable {D : Type*} [Finite D] (G : Hypermap D)

/-- the units the face of `x` may receive through the donors -/
noncomputable def inflow (Ds : List Part) (x : D) : ℤ :=
  ((orbitList G.face x).map fun w => (G.dsc1 Ds (G.edge w) : ℤ)).sum

/-- some dart of the face of `x` fits a donor exactly -/
def Sends (Ds : List Part) (x : D) : Prop := ∃ y, G.CFace x y ∧ 0 < dcount (G.ExactFitp y) Ds

def Bad (Ds : List Part) (x : D) : Prop :=
  1 < G.dscore x ∨ (G.dscore x = 1 ∧ ¬ G.Sends Ds x) ∨ (1 ≤ G.inflow Ds x ∧ 0 < G.rscore Ds x)

variable {G}

theorem rscore_eq (Ds : List Part) (x : D) : G.rscore Ds x = G.dscore x + G.inflow Ds x := rfl

theorem inflow_cface (Ds : List Part) {x y : D} (h : G.CFace x y) : G.inflow Ds x = G.inflow Ds y := by
  rw [inflow, inflow, ((G.perm_orbitList h).map _).sum_eq]

theorem sends_cface (Ds : List Part) {x y : D} (h : G.CFace x y) : G.Sends Ds x ↔ G.Sends Ds y :=
  ⟨fun ⟨z, hz, hf⟩ => ⟨z, h.symm.trans hz, hf⟩, fun ⟨z, hz, hf⟩ => ⟨z, h.trans hz, hf⟩⟩

theorem bad_cface (Ds : List Part) {x y : D} (h : G.CFace x y) : G.Bad Ds x ↔ G.Bad Ds y := by
  unfold Bad
  rw [G.dscore_cface h, inflow_cface Ds h, rscore_cface Ds h, sends_cface Ds h]

theorem inflow_mirror (hp : G.Plain) (hc : G.Cubic) (base : List Part) (hb : ∀ p ∈ base, 0 < p.size) (x : D) :
    G.mirror.inflow (symmetrizeDrules base) x = G.inflow (symmetrizeDrules base) x := by
  have h1 := rscore_mirror hp hc base hb x
  rw [rscore_eq, rscore_eq, dscore_mirror hp hc] at h1
  omega

theorem sends_mirror (hp : G.Plain) (hc : G.Cubic) (base : List Part) (hb : ∀ p ∈ base, 0 < p.size) (x : D) :
    G.mirror.Sends (symmetrizeDrules base) x ↔ G.Sends (symmetrizeDrules base) x := by
  have hcf : ∀ a b : D, G.mirror.CFace a b ↔ G.CFace a b := by
    intro a b
    show (G.mirror.face).SameCycle a b ↔ G.face.SameCycle a b
    rw [mirror_face]; exact Equiv.Perm.sameCycle_inv
  have h5 : ∀ y : D, G.CFace y (G.face^[5] y) := fun y => ⟨5, by simp [Equiv.Perm.coe_pow]⟩
  constructor
  · rintro ⟨y, hy, hf⟩
    -- the fit at `y` in the mirror is a fit at the dart five steps back in the map
    have hk := dcount_symmetrizeDrules_mirror hp hc (G.mirror.face^[5] y) base hb
    have hback : G.face^[5] (G.mirror.face^[5] y) = y := by
      rw [mirror_face, ← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow, inv_pow]
      exact (G.face ^ 5).apply_symm_apply y
    rw [hback] at hk
    refine ⟨G.mirror.face^[5] y, ?_, by rw [← hk]; exact hf⟩
    have : G.CFace y (G.mirror.face^[5] y) := by
      have h := h5 (G.mirror.face^[5] y); rw [hback] at h; exact h.symm
    exact ((hcf x y).1 hy).trans this
  · rintro ⟨y, hy, hf⟩
    have hk := dcount_symmetrizeDrules_mirror hp hc y base hb
    refine ⟨G.face^[5] y, (hcf _ _).2 (hy.trans (h5 y)), by rw [hk]; exact hf⟩

theorem bad_mirror (hp : G.Plain) (hc : G.Cubic) (base : List Part) (hb : ∀ p ∈ base, 0 < p.size) (x : D) :
    G.mirror.Bad (symmetrizeDrules base) x ↔ G.Bad (symmetrizeDrules base) x := by
  unfold Bad
  rw [dscore_mirror hp hc, inflow_mirror hp hc base hb, rscore_mirror hp hc base hb, sends_mirror hp hc base hb]

/-- **No bad hub ⇒ contradiction.** The native share rule's top step: with donors `Ds`, if no dart is bad the
map is not planar plain cubic connected. -/
theorem false_of_not_bad [Fintype G.Face] [DecidableEq G.Face] (hG : G.PlanarPlainCubicConnected)
    (Ds : List Part) (hnb : ∀ x, ¬ G.Bad Ds x) : False := by
  classical
  have hplain : G.Plain := hG.1.1.1
  have hle1 : ∀ x, G.dscore x ≤ 1 := fun x => by
    by_contra h; exact hnb x (Or.inl (by omega))
  refine false_of_safe_opt hG Ds (fun q => ?_) ?_
  · induction q using Quotient.inductionOn with
    | h x => exact hle1 x
  intro q hq
  induction q using Quotient.inductionOn with
  | h y =>
  have hy1 : G.dscore y = 1 := by simpa using hq
  have hs : G.Sends Ds y := by
    by_contra h; exact hnb y (Or.inr (Or.inl ⟨hy1, h⟩))
  obtain ⟨y', hyy, hpos⟩ := hs
  obtain ⟨d, hd, hfit⟩ : ∃ d ∈ Ds, G.ExactFitp y' d := by
    unfold dcount at hpos
    obtain ⟨d, hd, h⟩ := List.countP_pos_iff.1 hpos
    exact ⟨d, hd, by simpa using h⟩
  set x := G.invFace2 (G.edge (G.face (G.face y'))) with hx
  have hrx : Quotient.mk (Equiv.Perm.SameCycle.setoid G.face) (G.edge (G.face (G.face y'))) = Quotient.mk _ x := by
    apply Quotient.sound
    have := G.cface_face x
    have h2 := G.cface_face (G.face x)
    rw [hx, G.face_face_invFace2] at h2
    rw [hx] at this ⊢
    exact (this.trans h2).symm
  have hsend : G.SendsTo Ds (Quotient.mk _ y) (Quotient.mk _ x) :=
    ⟨y', Quotient.sound hyy.symm, hrx, d, hd, hfit⟩
  have hmem : Quotient.mk _ y ∈ G.load1 Ds (Quotient.mk _ x) := by
    simp only [load1, mem_filter, mem_univ, true_and]; exact ⟨hq, hsend⟩
  have hload := load_le_inflow hplain Ds x
  have h1 : (1 : ℤ) ≤ (G.load1 Ds (Quotient.mk _ x)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  have hr : G.rscore Ds x ≤ 0 := by
    by_contra h
    exact hnb x (Or.inr (Or.inr ⟨by rw [rscore_eq] at hload; omega, by omega⟩))
  obtain ⟨hneg, hcard⟩ := safe_of_rscore hplain Ds x hr hmem
  exact ⟨Quotient.mk _ x, hsend, hneg, hcard⟩

end FourColor.Hypermap

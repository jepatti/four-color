import FCT.Expand
import FCT.RingCut
import Thomassen.Zoo

/-!
# Thomassen on planar maps: definitions and the induction skeleton

The faces of a planar map play the vertices of Thomassen's near-triangulation. The *outside* is
the node `inf` of a root dart `ρ`; the faces at `inf` are the outer vertices, `A = face ρ` and
`B = face (e ρ)` the precolored edge. The class `ClassN`: plain, planar, bridgeless, cubic away
from `inf`, and `inf` unpinched (each face meets `inf` at most once).

Faces are labelled into an ambient type `V0` by `φ` (constant on faces, injective on faces), with
the ambient adjacency `Adj0` equal to face adjacency (`AdjOK`). The main theorem `bridge` puts the
labelled faces in Thomassen's class `Zoo.Thomassen.Dec`, so its coloring theorem applies.
-/

namespace FCT.Thom

open Equiv Function FCT FCT.Map Zoo.Thomassen

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Faces of `x` and `y` are adjacent: some edge has one side on each. -/
def Adjc (H : Map E) (x y : E) : Prop := ∃ z, H.f.SameCycle x z ∧ H.f.SameCycle y (H.e z)

/-- The class: plain planar bridgeless, cubic away from the node of `ρ`, that node unpinched. -/
structure ClassN (H : Map E) (ρ : E) : Prop where
  plain : H.Plain
  planar : H.Planar
  bridgeless : H.Bridgeless
  cubic : ∀ z, ¬ H.n.SameCycle ρ z → H.n (H.n (H.n z)) = z
  unpinched : ∀ z z', H.n.SameCycle ρ z → H.n.SameCycle ρ z' → H.f.SameCycle z z' → z = z'

/-- `φ` labels faces: constant on each face, different faces get different labels. -/
structure FaceLab {V0 : Type} (H : Map E) (φ : E → V0) : Prop where
  const : ∀ z, φ (H.f z) = φ z
  inj : ∀ x y, φ x = φ y → H.f.SameCycle x y

/-- The ambient adjacency is face adjacency. -/
def AdjOK {V0 : Type} (Adj0 : V0 → V0 → Prop) (H : Map E) (φ : E → V0) : Prop :=
  ∀ x y, Adj0 (φ x) (φ y) ↔ Adjc H x y

variable {V0 : Type} [DecidableEq V0]

/-- The outer labels (faces at the node of `ρ`). -/
noncomputable def outer (H : Map E) (ρ : E) (φ : E → V0) : List V0 :=
  open Classical in ((Finset.univ.filter fun z => H.n.SameCycle ρ z).image φ).toList

/-- The goal for one labelled rooted map. -/
def Goal (Adj0 : V0 → V0 → Prop) (H : Map E) (ρ : E) (φ : E → V0) : Prop :=
  Dec Adj0 (Finset.univ.image φ) (φ ρ) (φ (H.e ρ)) (outer H ρ φ)

/-- The induction hypothesis: all smaller labelled rooted maps in the class. -/
def IHyp (Adj0 : V0 → V0 → Prop) (N : ℕ) : Prop :=
  ∀ {E' : Type} [Fintype E'] [DecidableEq E'] (H' : Map E') (ρ' : E') (φ' : E' → V0),
    Fintype.card E' < N → ClassN H' ρ' → FaceLab H' φ' → AdjOK Adj0 H' φ' → Goal Adj0 H' ρ' φ'

theorem mem_outer {H : Map E} {ρ : E} {φ : E → V0} {v : V0} :
    v ∈ outer H ρ φ ↔ ∃ z, H.n.SameCycle ρ z ∧ φ z = v := by
  classical
  unfold outer
  rw [Finset.mem_toList]
  simp

/-! ## Base case: only the two root faces -/

theorem base {Adj0 : V0 → V0 → Prop} {H : Map E} {ρ : E} {φ : E → V0} (hN : ClassN H ρ)
    (hF : FaceLab H φ) (hb : ∀ z, H.f.SameCycle ρ z ∨ H.f.SameCycle (H.e ρ) z) :
    Goal Adj0 H ρ φ := by
  have hfc : ∀ x y, H.f.SameCycle x y → φ x = φ y := by
    intro x y h
    obtain ⟨i, rfl⟩ := h
    induction i using Int.induction_on with
    | zero => simp
    | succ i ih =>
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hF.const]; exact ih
    | pred i ih =>
      rw [ih, sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
      have := hF.const (H.f⁻¹ ((H.f ^ (-(i : ℤ))) x))
      simpa using this
  have hab : φ ρ ≠ φ (H.e ρ) := fun h => hN.bridgeless ρ (hF.inj _ _ h)
  have himg : Finset.univ.image φ = {φ ρ, φ (H.e ρ)} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨z, rfl⟩
      rcases hb z with h | h
      · exact Or.inl (hfc _ _ h).symm
      · exact Or.inr (hfc _ _ h).symm
    · rintro (rfl | rfl)
      · exact ⟨ρ, rfl⟩
      · exact ⟨_, rfl⟩
  unfold Goal
  rw [himg]
  refine Dec.relax _ _ _ _ [] (Dec.edge _ _ hab) ?_ (fun z hz => by simp at hz)
  intro v hv
  obtain ⟨z, -, rfl⟩ := mem_outer.mp hv
  rcases hb z with h | h
  · simp [hfc _ _ h]
  · simp [hfc _ _ h]

end FCT.Thom

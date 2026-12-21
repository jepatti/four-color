import FourColor.CfMap

set_option autoImplicit false

/-!
# Hypermap isomorphisms and the construction steps

Step A1 of the chord-reducer route.  An isomorphism of hypermaps is an equivalence of
dart types commuting with `edge` and `node` (so with `face`).  The `U` and `N` construction
steps are functorial for isomorphisms that respect the reference dart.
-/

namespace FourColor.Hypermap
open Equiv Equiv.Perm

/-- An isomorphism of hypermaps. -/
structure HIso {D D' : Type*} (G : Hypermap D) (G' : Hypermap D') where
  e : D ≃ D'
  edge : ∀ x, e (G.edge x) = G'.edge (e x)
  node : ∀ x, e (G.node x) = G'.node (e x)

namespace HIso
variable {D D' D'' : Type*} {G : Hypermap D} {G' : Hypermap D'} {G'' : Hypermap D''}

theorem face (i : HIso G G') (x : D) : i.e (G.face x) = G'.face (i.e x) := by
  -- node (face (edge y)) = y on both sides
  have h1 : ∀ y, G.node (G.face (G.edge y)) = y := fun y => by
    have := congrArg (fun p : Perm D => p y) G.node_face_edge; simpa using this
  have h2 : ∀ y, G'.node (G'.face (G'.edge y)) = y := fun y => by
    have := congrArg (fun p : Perm D' => p y) G'.node_face_edge; simpa using this
  obtain ⟨y, rfl⟩ := G.edge.surjective x
  apply G'.node.injective
  rw [← i.node, h1, i.edge, h2]

theorem node_inv (i : HIso G G') (x : D) : i.e (G.node⁻¹ x) = G'.node⁻¹ (i.e x) := by
  rw [Perm.eq_inv_iff_eq, ← i.node]; simp

/-- The identity isomorphism. -/
def refl (G : Hypermap D) : HIso G G := ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-- Composition. -/
def trans (i : HIso G G') (j : HIso G' G'') : HIso G G'' :=
  ⟨i.e.trans j.e, fun x => by simp [i.edge, j.edge], fun x => by simp [i.node, j.node]⟩

/-- Inverse. -/
def symm (i : HIso G G') : HIso G' G :=
  ⟨i.e.symm, fun x => by rw [Equiv.symm_apply_eq, i.edge]; simp,
    fun x => by rw [Equiv.symm_apply_eq, i.node]; simp⟩

/-- Transport along an equality of hypermaps. -/
def ofEq {H H' : Hypermap D} (h : H = H') : HIso H H' := h ▸ refl H

@[simp] theorem ofEq_e {H H' : Hypermap D} (h : H = H') (x : D) : (ofEq h).e x = x := by
  subst h; rfl

end HIso

/-- The equivalence of extended dart types induced by an equivalence. -/
def ecpEquiv {D D' : Type*} (e : D ≃ D') : EcpDart D ≃ EcpDart D' where
  toFun | .X => .X | .Xe => .Xe | .icp x => .icp (e x)
  invFun | .X => .X | .Xe => .Xe | .icp x => .icp (e.symm x)
  left_inv u := by cases u <;> simp
  right_inv u := by cases u <;> simp

@[simp] theorem ecpEquiv_icp {D D' : Type*} (e : D ≃ D') (x : D) :
    ecpEquiv e (.icp x) = .icp (e x) := rfl
@[simp] theorem ecpEquiv_X {D D' : Type*} (e : D ≃ D') : ecpEquiv e (.X : EcpDart D) = .X := rfl
@[simp] theorem ecpEquiv_Xe {D D' : Type*} (e : D ≃ D') : ecpEquiv e (.Xe : EcpDart D) = .Xe := rfl

section Steps
variable {D D' : Type*} [Finite D] [DecidableEq D] [Finite D'] [DecidableEq D']
variable {G : Hypermap D} {G' : Hypermap D'}

/-- The `U` step is functorial. -/
def HIso.ecpU (i : HIso G G') {x₀ : D} {x₀' : D'} (hp : i.e x₀ = x₀') :
    HIso (ecpUMap G x₀) (ecpUMap G' x₀') where
  e := ecpEquiv i.e
  edge u := by cases u <;> simp [ecpEdge, i.edge]
  node u := by
    subst hp
    cases u with
    | X => rfl
    | Xe => simp [ecpUNode, i.node]
    | icp y =>
      simp only [ecpUMap_node, ecpUNode, ecpEquiv_icp, ← i.node, i.e.apply_eq_iff_eq]
      split_ifs <;> simp [i.node]

/-- The `N` step is functorial. -/
def HIso.ecpN (i : HIso G G') {x₀ : D} {x₀' : D'} (hp : i.e x₀ = x₀') :
    HIso (ecpNMap G x₀) (ecpNMap G' x₀') where
  e := ecpEquiv i.e
  edge u := by cases u <;> simp [ecpEdge, i.edge]
  node u := by
    subst hp
    cases u with
    | X =>
      simp only [ecpNMap_node, ecpNNode, ecpEquiv_X, ← i.node, ← i.node_inv, i.e.apply_eq_iff_eq]
      split_ifs <;> simp
    | Xe =>
      simp only [ecpNMap_node, ecpNNode, ecpEquiv_Xe, ecpEquiv_icp]
      rw [i.node_inv]
    | icp y =>
      simp only [ecpNMap_node, ecpNNode, ecpEquiv_icp, ← i.node, i.e.apply_eq_iff_eq]
      split_ifs <;> simp [i.node]

end Steps

end FourColor.Hypermap

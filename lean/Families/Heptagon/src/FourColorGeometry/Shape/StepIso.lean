import FourColor.CfMap

/-! # Construction steps respect pointed isomorphisms

`PIso M M'`: a bijection of darts that commutes with `edge` and `node` and sends the base dart to the base dart
(`face` then commutes too, `PIso.face`). Every configuration step (`R n`, `Y`, `H`) lifts such an isomorphism
(`PIso.step`), so two programs with the same outer steps and isomorphic inner maps give isomorphic maps
(`PIso.append`): an isomorphism between two fixed inner pieces serves every member of a family at once. -/

namespace FourColor

open Hypermap

/-- A pointed isomorphism of pointed maps. -/
structure PIso (M M' : PointedMap) where
  /-- The bijection of darts. -/
  e : M.Dart ≃ M'.Dart
  edge : ∀ x, e (M.map.edge x) = M'.map.edge (e x)
  node : ∀ x, e (M.map.node x) = M'.map.node (e x)
  point : e M.point = M'.point

/-- The bijection of extended dart types induced by a bijection. -/
def ecpEquiv {A B : Type} (f : A ≃ B) : EcpDart A ≃ EcpDart B where
  toFun u := match u with
    | .X => .X
    | .Xe => .Xe
    | .icp x => .icp (f x)
  invFun u := match u with
    | .X => .X
    | .Xe => .Xe
    | .icp x => .icp (f.symm x)
  left_inv u := by cases u <;> simp
  right_inv u := by cases u <;> simp

section maps
set_option linter.unusedSectionVars false
variable {D D' : Type} [Finite D] [Finite D'] [DecidableEq D] [DecidableEq D']
  (G : Hypermap D) (G' : Hypermap D') (f : D ≃ D')

theorem node_inv_map (hn : ∀ x, f (G.node x) = G'.node (f x)) (x : D) :
    f (G.node⁻¹ x) = G'.node⁻¹ (f x) := by
  rw [eq_comm, Equiv.Perm.inv_eq_iff_eq, ← hn]; simp

theorem ecpEdge_map (he : ∀ x, f (G.edge x) = G'.edge (f x)) (u : EcpDart D) :
    ecpEquiv f (ecpEdge G u) = ecpEdge G' (ecpEquiv f u) := by
  cases u <;> simp [ecpEdge, ecpEquiv, he]

theorem ecpUNode_map (hn : ∀ x, f (G.node x) = G'.node (f x)) (x₀ : D) (u : EcpDart D) :
    ecpEquiv f (ecpUNode G x₀ u) = ecpUNode G' (f x₀) (ecpEquiv f u) := by
  cases u with
  | X => rfl
  | Xe => simp [ecpUNode, ecpEquiv, hn]
  | icp y =>
    simp only [ecpUNode, ecpEquiv, Equiv.coe_fn_mk, ← hn, f.apply_eq_iff_eq]
    split_ifs <;> rfl

theorem ecpNNode_map (hn : ∀ x, f (G.node x) = G'.node (f x)) (x₀ : D) (u : EcpDart D) :
    ecpEquiv f (ecpNNode G x₀ u) = ecpNNode G' (f x₀) (ecpEquiv f u) := by
  have hi := node_inv_map G G' f hn
  cases u with
  | X =>
    simp only [ecpNNode, ecpEquiv, Equiv.coe_fn_mk, ← hn, ← hi, f.apply_eq_iff_eq]
    split_ifs <;> rfl
  | Xe =>
    show ecpEquiv f (.icp (G.node⁻¹ x₀)) = .icp (G'.node⁻¹ (f x₀))
    rw [← hi]; rfl
  | icp y =>
    simp only [ecpNNode, ecpEquiv, Equiv.coe_fn_mk, ← hn, f.apply_eq_iff_eq]
    split_ifs <;> rfl

end maps

namespace PIso

variable {M M' : PointedMap} (φ : PIso M M')

theorem node_inv (x : M.Dart) : φ.e (M.map.node⁻¹ x) = M'.map.node⁻¹ (φ.e x) :=
  node_inv_map M.map M'.map φ.e φ.node x

theorem face (x : M.Dart) : φ.e (M.map.face x) = M'.map.face (φ.e x) := by
  have h : ∀ y, φ.e (M.map.face (M.map.edge y)) = M'.map.face (M'.map.edge (φ.e y)) := fun y => by
    rw [face_edge, face_edge, φ.node_inv]
  have := h (M.map.edge⁻¹ x)
  rw [← φ.edge] at this
  simpa using this

theorem node_inv_pow (n : ℕ) (x : M.Dart) :
    φ.e ((M.map.node⁻¹ ^ n) x) = (M'.map.node⁻¹ ^ n) (φ.e x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, φ.node_inv]

/-- The identity. -/
def refl (M : PointedMap) : PIso M M := ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, rfl⟩

/-- The inverse. -/
def symm : PIso M' M where
  e := φ.e.symm
  edge x := by rw [Equiv.symm_apply_eq, φ.edge]; simp
  node x := by rw [Equiv.symm_apply_eq, φ.node]; simp
  point := by rw [Equiv.symm_apply_eq, φ.point]

/-- Composition. -/
def trans {M'' : PointedMap} (ψ : PIso M' M'') : PIso M M'' where
  e := φ.e.trans ψ.e
  edge x := by simp [φ.edge, ψ.edge]
  node x := by simp [φ.node, ψ.node]
  point := by simp [φ.point, ψ.point]

/-- The `R n` step. -/
noncomputable def ecpR (n : ℕ) : PIso (M.ecpR n) (M'.ecpR n) where
  e := φ.e
  edge := φ.edge
  node := φ.node
  point := by
    show φ.e (M.map.ecpRPoint M.point n) = M'.map.ecpRPoint M'.point n
    rw [ecpRPoint, ecpRPoint, φ.node_inv_pow, φ.point]

/-- The `U` step. -/
noncomputable def ecpU : PIso M.ecpU M'.ecpU where
  e := ecpEquiv φ.e
  edge u := ecpEdge_map M.map M'.map φ.e φ.edge u
  node u := by
    have := ecpUNode_map M.map M'.map φ.e φ.node M.point u
    rw [φ.point] at this
    exact this
  point := rfl

/-- The `N` step. -/
noncomputable def ecpN : PIso M.ecpN M'.ecpN where
  e := ecpEquiv φ.e
  edge u := ecpEdge_map M.map M'.map φ.e φ.edge u
  node u := by
    have := ecpNNode_map M.map M'.map φ.e φ.node M.point u
    rw [φ.point] at this
    exact this
  point := rfl

/-- **A configuration step lifts a pointed isomorphism.** -/
noncomputable def step {cp cp' : CProg} (φ : PIso (cpmap cp) (cpmap cp')) :
    (s : CpStep) → s.IsConfig → PIso (cpmap (s :: cp)) (cpmap (s :: cp'))
  | .R n, _ => φ.ecpR n
  | .Y, _ => φ.ecpU.ecpN
  | .H, _ => φ.ecpU.ecpN.ecpN
  | .R', h => h.elim
  | .U, h => h.elim
  | .K, h => h.elim
  | .A, h => h.elim

/-- **Same outer steps, isomorphic inner maps: isomorphic maps.** -/
noncomputable def append {cp cp' : CProg} (φ : PIso (cpmap cp) (cpmap cp')) :
    (w : CProg) → (∀ s ∈ w, s.IsConfig) → PIso (cpmap (w ++ cp)) (cpmap (w ++ cp'))
  | [], _ => φ
  | s :: w, h => (append φ w (fun t ht => h t (List.mem_cons_of_mem _ ht))).step s (h s List.mem_cons_self)

end PIso

end FourColor


import FourColor.Genred.FlipProg

set_option autoImplicit false

/-!
# The seed: flipping the diagonal of the diamond is a rotation

Step A3 of the chord-reducer route.  `cpmap [Y, Y]` is the diamond: two junctions, ring 4.
Flipping its diagonal gives the diamond with the reference dart rotated by three.
(Also checked by simulation.)
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

section YNode
variable {D : Type*} [Finite D] [DecidableEq D] (G : Hypermap D) (x₀ : D)

/-- The node map after a `Y` step (a `U` step then an `N` step), in closed form. -/
theorem ecpY_node (u : EcpDart (EcpDart D)) :
    (ecpNMap (ecpUMap G x₀) .X).node u = match u with
      | .X => .icp .Xe
      | .Xe => .icp (.icp (G.node x₀))
      | .icp .X => .Xe
      | .icp .Xe => if G.node x₀ = x₀ then .X else .icp (.icp (G.node (G.node x₀)))
      | .icp (.icp z) =>
          if z = G.node x₀ then .icp .X else if z = x₀ then .X else .icp (.icp (G.node z)) := by
  rcases u with _ | _ | (_ | _ | z)
  · simp [ecpNNode, node_inv_ecpU_X, ecpUNode]
  · simp [ecpNNode, node_inv_ecpU_X]
  · simp [ecpNNode]
  · by_cases h : G.node x₀ = x₀
    · simp [ecpNNode, ecpUNode, h]
    · have h' : G.node (G.node x₀) ≠ G.node x₀ := fun e => h (G.node.injective e)
      simp [ecpNNode, ecpUNode, h, h']
  · by_cases h : z = G.node x₀
    · simp [ecpNNode, ecpUNode, h]
    · by_cases h2 : z = x₀
      · subst h2; simp [ecpNNode, ecpUNode, h]
      · have h3 : G.node z ≠ G.node x₀ := fun e => h2 (G.node.injective e)
        simp [ecpNNode, ecpUNode, h, h2, h3]

end YNode

namespace Seed

abbrev D2 := EcpDart (EcpDart Bool)
abbrev D4 := EcpDart (EcpDart D2)

/-- The triangle `cpmap [Y]` and the diamond `cpmap [Y, Y]`, as plain hypermaps. -/
noncomputable abbrev GT : Hypermap D2 := ecpNMap (ecpUMap PointedMap.cpmap0Map true) .X
noncomputable abbrev GD : Hypermap D4 := ecpNMap (ecpUMap GT .X) .X

def tnode : D2 → D2
  | .X => .icp .Xe
  | .Xe => .icp (.icp false)
  | .icp .X => .Xe
  | .icp .Xe => .icp (.icp true)
  | .icp (.icp z) => if z = false then .icp .X else .X

def dnode : D4 → D4
  | .X => .icp .Xe
  | .Xe => .icp (.icp (tnode .X))
  | .icp .X => .Xe
  | .icp .Xe => .icp (.icp (tnode (tnode .X)))
  | .icp (.icp z) => if z = tnode .X then .icp .X else if z = .X then .X else .icp (.icp (tnode z))

def dedge : D4 → D4
  | .X => .Xe
  | .Xe => .X
  | .icp .X => .icp .Xe
  | .icp .Xe => .icp .X
  | .icp (.icp .X) => .icp (.icp .Xe)
  | .icp (.icp .Xe) => .icp (.icp .X)
  | .icp (.icp (.icp .X)) => .icp (.icp (.icp .Xe))
  | .icp (.icp (.icp .Xe)) => .icp (.icp (.icp .X))
  | .icp (.icp (.icp (.icp b))) => .icp (.icp (.icp (.icp (!b))))

theorem GT_node (u : D2) : GT.node u = tnode u := by
  rw [ecpY_node]
  rcases u with _ | _ | (_ | _ | z) <;> simp [tnode, PointedMap.cpmap0Map]
  cases z <;> simp

theorem GD_node (u : D4) : GD.node u = dnode u := by
  rw [ecpY_node]
  simp only [GT_node]
  rcases u with _ | _ | (_ | _ | z) <;> simp [dnode, tnode]

theorem GD_edge (u : D4) : GD.edge u = dedge u := by
  rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | b))) <;> rfl

/-- The diagonal of the diamond. -/
abbrev dg : D4 := .icp (.icp (.icp .X))

/-- The isomorphism from the rotated diamond to the flipped diamond. -/
def eFun : D4 → D4
  | .X => .icp (.icp .X)
  | .Xe => .icp (.icp .Xe)
  | .icp .X => .Xe
  | .icp .Xe => .X
  | .icp (.icp .X) => .icp (.icp (.icp (.icp true)))
  | .icp (.icp .Xe) => .icp (.icp (.icp (.icp false)))
  | .icp (.icp (.icp .X)) => .icp (.icp (.icp .X))
  | .icp (.icp (.icp .Xe)) => .icp (.icp (.icp .Xe))
  | .icp (.icp (.icp (.icp true))) => .icp .Xe
  | .icp (.icp (.icp (.icp false))) => .icp .X

def eInv : D4 → D4
  | .icp (.icp .X) => .X
  | .icp (.icp .Xe) => .Xe
  | .Xe => .icp .X
  | .X => .icp .Xe
  | .icp (.icp (.icp (.icp true))) => .icp (.icp .X)
  | .icp (.icp (.icp (.icp false))) => .icp (.icp .Xe)
  | .icp (.icp (.icp .X)) => .icp (.icp (.icp .X))
  | .icp (.icp (.icp .Xe)) => .icp (.icp (.icp .Xe))
  | .icp .Xe => .icp (.icp (.icp (.icp true)))
  | .icp .X => .icp (.icp (.icp (.icp false)))

def eEquiv : D4 ≃ D4 where
  toFun := eFun
  invFun := eInv
  left_inv u := by
    rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _)))) <;> rfl
  right_inv u := by
    rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _)))) <;> rfl

/-- **The seed isomorphism**: the diamond is isomorphic to its flip at the diagonal. -/
noncomputable def seedIso : HIso GD (GD.flip dg) where
  e := eEquiv
  edge u := by
    change eFun (GD.edge u) = GD.edge (eFun u)
    simp only [GD_edge]
    rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _)))) <;> rfl
  node u := by
    change eFun (GD.node u) = GD.node (GD.flipSigma dg (eFun u))
    simp only [flipSigma, fa1, fa2, fed, fb1, fb2, GD_node, GD_edge, Perm.mul_apply]
    rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _)))) <;> decide


theorem ecpRPoint_three {D : Type*} {G : Hypermap D} {x y : D}
    (h : G.node (G.node (G.node y)) = x) : G.ecpRPoint x 3 = y := by
  unfold Hypermap.ecpRPoint
  rw [← h]
  simp [pow_succ]

theorem not_cnode_of_inv {D : Type*} {G : Hypermap D} (P : D → Prop)
    (h : ∀ u, P (G.node u) ↔ P u) {x y : D} (hx : P x) (hy : ¬ P y) : ¬ G.CNode x y := by
  have H : ∀ i : ℤ, P ((G.node ^ i) x) := by
    intro i
    induction i using Int.induction_on with
    | zero => simpa using hx
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
      exact (h _).mpr ih
    | pred n ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
      apply (h _).mp
      simpa using ih
  rintro ⟨i, rfl⟩
  exact hy (H i)

/-- The ring darts of the diamond. -/
def onRing : D4 → Bool
  | .X => true
  | .icp .Xe => true
  | .icp (.icp .X) => true
  | .icp (.icp (.icp (.icp true))) => true
  | _ => false

theorem onRing_node (u : D4) : onRing (GD.node u) = true ↔ onRing u = true := by
  rw [GD_node]
  rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _)))) <;> decide

/-- **The seed relation**: the diamond rotated by three is the diamond with its diagonal
flipped. -/
noncomputable def seedRel : FlipRel (cpmap [.Y, .Y]) (cpmap [.R 3, .Y, .Y]) dg where
  iso := seedIso
  point := by
    have : (cpmap [.Y, .Y]).map.ecpRPoint (cpmap [.Y, .Y]).point 3 = (.icp .Xe : D4) :=
      ecpRPoint_three (G := GD) (x := (.X : D4)) (by simp only [GD_node]; decide)
    change eFun ((cpmap [.Y, .Y]).map.ecpRPoint (cpmap [.Y, .Y]).point 3) = .X
    rw [this]; rfl
  off1 := fun h => not_cnode_of_inv (G := GD) (fun u => onRing u = true) onRing_node
    (x := .X) (y := dg) rfl (by decide) (Hypermap.mem_cpring.mp h)
  off2 := fun h => not_cnode_of_inv (G := GD) (fun u => onRing u = true) onRing_node
    (x := .X) (y := dedge dg) rfl (by decide) (Hypermap.mem_cpring.mp h)

/-- **A flip at the seed diagonal, for any configuration program on top of the diamond**: the
program run on the diamond rotated by three is the program run on the diamond, flipped at the
image of the diagonal. -/
noncomputable def progRel (cp1 : CProg) (h : ∀ s ∈ cp1, s.IsConfig) :
    FlipRel (cpmap (cp1.reverseAux [.Y, .Y])) (cpmap (cp1.reverseAux [.R 3, .Y, .Y]))
      (injcp cp1 [.Y, .Y] dg) :=
  seedRel.run cp1 h

end Seed
end FourColor

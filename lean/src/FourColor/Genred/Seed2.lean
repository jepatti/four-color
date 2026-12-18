import FourColor.Genred.FlipTwoSeed
import FourColor.Genred.FlipTwoOff

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# The 18-dart seed of a two-flip reducer

The two flipped E-links of the reducers G3, G4 are the two end diagonals of a
strip of four triangles (a triangulated hexagon, 18 darts).  Each of them is the diagonal of
the seed diamond under a presentation of that hexagon, so `Seed.progRel` applies twice; the
two presentations are linked by the pointed isomorphism `sPIso` of this file:

  MA = cpmap [.Y, .R 1, .Y, .R 2, .R 3, .Y, .Y]   (the hexagon after the first flip)
  MB = cpmap [.R 4, .Y, .Y, .R 2, .Y, .Y]         (the same map, second flip = the diagonal)

`ynode`/`yedge` give the node and edge maps after one `Y` step in closed form, so every level
is a composition of computable functions and the isomorphism checks go by `decide`.
(Data generated from a simulator.)
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

namespace Seed2

/-! ### One `Y` step in closed form -/

def ynode {D : Type*} [DecidableEq D] (nd : D → D) (x₀ : D) :
    EcpDart (EcpDart D) → EcpDart (EcpDart D)
  | .X => .icp .Xe
  | .Xe => .icp (.icp (nd x₀))
  | .icp .X => .Xe
  | .icp .Xe => if nd x₀ = x₀ then .X else .icp (.icp (nd (nd x₀)))
  | .icp (.icp z) => if z = nd x₀ then .icp .X else if z = x₀ then .X else .icp (.icp (nd z))

theorem ynode_eq {D : Type*} [Finite D] [DecidableEq D] {G : Hypermap D} {nd : D → D}
    (hn : ∀ u, G.node u = nd u) (x₀ : D) (u : EcpDart (EcpDart D)) :
    (ecpNMap (ecpUMap G x₀) .X).node u = ynode nd x₀ u := by
  rw [ecpY_node]
  simp only [hn]
  rcases u with _ | _ | (_ | _ | z) <;> simp [ynode]

def yedge {D : Type*} (ed : D → D) : EcpDart (EcpDart D) → EcpDart (EcpDart D)
  | .X => .Xe
  | .Xe => .X
  | .icp .X => .icp .Xe
  | .icp .Xe => .icp .X
  | .icp (.icp z) => .icp (.icp (ed z))

theorem yedge_eq {D : Type*} [Finite D] [DecidableEq D] {G : Hypermap D} {ed : D → D}
    (he : ∀ u, G.edge u = ed u) (x₀ : D) (u : EcpDart (EcpDart D)) :
    (ecpNMap (ecpUMap G x₀) .X).edge u = yedge ed u := by
  rcases u with _ | _ | (_ | _ | z)
  · rfl
  · rfl
  · rfl
  · rfl
  · show (EcpDart.icp (EcpDart.icp (G.edge z)) : EcpDart (EcpDart D)) = _
    rw [he]; rfl

/-! ### Rotations -/

theorem ecpRPoint_add {D : Type*} {G : Hypermap D} {x : D} {m n : ℕ} :
    G.ecpRPoint (G.ecpRPoint x m) n = G.ecpRPoint x (n + m) := by
  unfold Hypermap.ecpRPoint; rw [pow_add]; rfl

theorem ecpRPoint_one {D : Type*} {G : Hypermap D} {x y : D} (h : G.node y = x) :
    G.ecpRPoint x 1 = y := by
  unfold Hypermap.ecpRPoint; rw [← h]; simp

theorem ecpRPoint_two {D : Type*} {G : Hypermap D} {x y : D} (h : G.node (G.node y) = x) :
    G.ecpRPoint x 2 = y := by
  unfold Hypermap.ecpRPoint; rw [← h]; simp [pow_succ]

theorem ecpRPoint_four {D : Type*} {G : Hypermap D} {x y : D}
    (h : G.node (G.node (G.node (G.node y))) = x) : G.ecpRPoint x 4 = y := by
  unfold Hypermap.ecpRPoint; rw [← h]; simp [pow_succ]

theorem ecpRPoint_five {D : Type*} {G : Hypermap D} {x y : D}
    (h : G.node (G.node (G.node (G.node (G.node y)))) = x) : G.ecpRPoint x 5 = y := by
  unfold Hypermap.ecpRPoint; rw [← h]; simp [pow_succ]

/-! ### The four levels -/

abbrev T2 := Seed.D4
abbrev T3 := EcpDart (EcpDart T2)
abbrev T4 := EcpDart (EcpDart T3)

def pa : T2 := .icp (.icp .X)
def pa2 : T3 := .icp (.icp (.icp (.icp .X)))
def pb : T2 := .icp (.icp (.icp (.icp true)))
def qb : T4 := .icp (.icp (.icp (.icp .X)))

def n3a : T3 → T3 := ynode Seed.dnode pa
def n4a : T4 → T4 := ynode n3a pa2
def n3b : T3 → T3 := ynode Seed.dnode pb
def n4b : T4 → T4 := ynode n3b .X
def e3 : T3 → T3 := yedge Seed.dedge
def e4 : T4 → T4 := yedge e3

noncomputable abbrev MA : PointedMap := cpmap [.Y, .R 1, .Y, .R 2, .R 3, .Y, .Y]
noncomputable abbrev MB : PointedMap := cpmap [.R 4, .Y, .Y, .R 2, .Y, .Y]

/-! ### The maps of `MA` and `MB` in closed form -/

theorem pointA : (cpmap [.R 2, .R 3, .Y, .Y]).point = pa := by
  change Seed.GD.ecpRPoint (Seed.GD.ecpRPoint (.X : T2) 3) 2 = pa
  rw [ecpRPoint_add]
  exact ecpRPoint_five (by simp only [Seed.GD_node]; rfl)

theorem nodeA3 (u : T3) : (cpmap [.Y, .R 2, .R 3, .Y, .Y]).map.node u = n3a u := by
  change (ecpNMap (ecpUMap Seed.GD (cpmap [.R 2, .R 3, .Y, .Y]).point) .X).node u = _
  rw [pointA]
  exact ynode_eq Seed.GD_node pa u

theorem edgeA3 (u : T3) : (cpmap [.Y, .R 2, .R 3, .Y, .Y]).map.edge u = e3 u :=
  yedge_eq Seed.GD_edge _ u

theorem pointA2 : (cpmap [.R 1, .Y, .R 2, .R 3, .Y, .Y]).point = pa2 := by
  change (cpmap [.Y, .R 2, .R 3, .Y, .Y]).map.ecpRPoint (.X : T3) 1 = pa2
  exact ecpRPoint_one (by simp only [nodeA3]; rfl)

theorem nodeA (u : T4) : MA.map.node u = n4a u := by
  change (ecpNMap (ecpUMap (cpmap [.Y, .R 2, .R 3, .Y, .Y]).map
    (cpmap [.R 1, .Y, .R 2, .R 3, .Y, .Y]).point) .X).node u = _
  rw [pointA2]
  exact ynode_eq nodeA3 pa2 u

theorem edgeA (u : T4) : MA.map.edge u = e4 u := yedge_eq edgeA3 _ u

theorem pointB : (cpmap [.R 2, .Y, .Y]).point = pb := by
  change Seed.GD.ecpRPoint (.X : T2) 2 = pb
  exact ecpRPoint_two (by simp only [Seed.GD_node]; rfl)

theorem nodeB3 (u : T3) : (cpmap [.Y, .R 2, .Y, .Y]).map.node u = n3b u := by
  change (ecpNMap (ecpUMap Seed.GD (cpmap [.R 2, .Y, .Y]).point) .X).node u = _
  rw [pointB]
  exact ynode_eq Seed.GD_node pb u

theorem edgeB3 (u : T3) : (cpmap [.Y, .R 2, .Y, .Y]).map.edge u = e3 u :=
  yedge_eq Seed.GD_edge _ u

theorem nodeB (u : T4) : MB.map.node u = n4b u :=
  ynode_eq nodeB3 (.X) u

theorem edgeB (u : T4) : MB.map.edge u = e4 u := yedge_eq edgeB3 _ u

theorem pointB4 : MB.point = qb := by
  change (cpmap [.Y, .Y, .R 2, .Y, .Y]).map.ecpRPoint (.X : T4) 4 = qb
  exact ecpRPoint_four (by simp only [show ∀ u : T4,
    (cpmap [.Y, .Y, .R 2, .Y, .Y]).map.node u = n4b u from fun u => ynode_eq nodeB3 (.X) u]; rfl)

/-! ### The isomorphism -/

-- generated by our search tools
def sFun : T4 → T4
  | .X => .icp (.icp (.icp (.icp (.X))))
  | .Xe => .icp (.icp (.icp (.icp (.Xe))))
  | .icp (.X) => .icp (.icp (.icp (.icp (.icp (.X)))))
  | .icp (.Xe) => .icp (.icp (.icp (.icp (.icp (.Xe)))))
  | .icp (.icp (.X)) => .icp (.icp (.icp (.icp (.icp (.icp (.icp (.Xe)))))))
  | .icp (.icp (.Xe)) => .icp (.icp (.icp (.icp (.icp (.icp (.icp (.X)))))))
  | .icp (.icp (.icp (.X))) => .icp (.icp (.icp (.icp (.icp (.icp (.icp (.icp false)))))))
  | .icp (.icp (.icp (.Xe))) => .icp (.icp (.icp (.icp (.icp (.icp (.icp (.icp true)))))))
  | .icp (.icp (.icp (.icp (.X)))) => .icp (.icp (.icp (.icp (.icp (.icp (.Xe))))))
  | .icp (.icp (.icp (.icp (.Xe)))) => .icp (.icp (.icp (.icp (.icp (.icp (.X))))))
  | .icp (.icp (.icp (.icp (.icp (.X))))) => .icp (.icp (.Xe))
  | .icp (.icp (.icp (.icp (.icp (.Xe))))) => .icp (.icp (.X))
  | .icp (.icp (.icp (.icp (.icp (.icp (.X)))))) => .icp (.Xe)
  | .icp (.icp (.icp (.icp (.icp (.icp (.Xe)))))) => .icp (.X)
  | .icp (.icp (.icp (.icp (.icp (.icp (.icp (.X))))))) => .icp (.icp (.icp (.Xe)))
  | .icp (.icp (.icp (.icp (.icp (.icp (.icp (.Xe))))))) => .icp (.icp (.icp (.X)))
  | .icp (.icp (.icp (.icp (.icp (.icp (.icp (.icp false))))))) => .Xe
  | .icp (.icp (.icp (.icp (.icp (.icp (.icp (.icp true))))))) => .X

def sInv : T4 → T4
  | .icp (.icp (.icp (.icp (.X)))) => .X
  | .icp (.icp (.icp (.icp (.Xe)))) => .Xe
  | .icp (.icp (.icp (.icp (.icp (.X))))) => .icp (.X)
  | .icp (.icp (.icp (.icp (.icp (.Xe))))) => .icp (.Xe)
  | .icp (.icp (.icp (.icp (.icp (.icp (.icp (.Xe))))))) => .icp (.icp (.X))
  | .icp (.icp (.icp (.icp (.icp (.icp (.icp (.X))))))) => .icp (.icp (.Xe))
  | .icp (.icp (.icp (.icp (.icp (.icp (.icp (.icp false))))))) => .icp (.icp (.icp (.X)))
  | .icp (.icp (.icp (.icp (.icp (.icp (.icp (.icp true))))))) => .icp (.icp (.icp (.Xe)))
  | .icp (.icp (.icp (.icp (.icp (.icp (.Xe)))))) => .icp (.icp (.icp (.icp (.X))))
  | .icp (.icp (.icp (.icp (.icp (.icp (.X)))))) => .icp (.icp (.icp (.icp (.Xe))))
  | .icp (.icp (.Xe)) => .icp (.icp (.icp (.icp (.icp (.X)))))
  | .icp (.icp (.X)) => .icp (.icp (.icp (.icp (.icp (.Xe)))))
  | .icp (.Xe) => .icp (.icp (.icp (.icp (.icp (.icp (.X))))))
  | .icp (.X) => .icp (.icp (.icp (.icp (.icp (.icp (.Xe))))))
  | .icp (.icp (.icp (.Xe))) => .icp (.icp (.icp (.icp (.icp (.icp (.icp (.X)))))))
  | .icp (.icp (.icp (.X))) => .icp (.icp (.icp (.icp (.icp (.icp (.icp (.Xe)))))))
  | .Xe => .icp (.icp (.icp (.icp (.icp (.icp (.icp (.icp false)))))))
  | .X => .icp (.icp (.icp (.icp (.icp (.icp (.icp (.icp true)))))))

def sEquiv : T4 ≃ T4 where
  toFun := sFun
  invFun := sInv
  left_inv u := by rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _)))))))) <;> rfl
  right_inv u := by rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _)))))))) <;> rfl

theorem sFun_edge (u : T4) : sFun (e4 u) = e4 (sFun u) := by
  rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _)))))))) <;> rfl

theorem sFun_node (u : T4) : sFun (n4a u) = n4b (sFun u) := by
  rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _)))))))) <;> rfl

/-- **The two presentations of the once flipped hexagon are isomorphic.** -/
noncomputable def sIso : HIso MA.map MB.map where
  e := sEquiv
  edge u := by
    have e1 : MA.map.edge u = e4 u := edgeA u
    have e2 : MB.map.edge (sFun u) = e4 (sFun u) := edgeB (sFun u)
    change sFun (MA.map.edge u) = MB.map.edge (sFun u)
    rw [e1, e2]
    exact sFun_edge u
  node u := by
    have e1 : MA.map.node u = n4a u := nodeA u
    have e2 : MB.map.node (sFun u) = n4b (sFun u) := nodeB (sFun u)
    change sFun (MA.map.node u) = MB.map.node (sFun u)
    rw [e1, e2]
    exact sFun_node u

/-- **The pointed isomorphism used to chain the two flips.** -/
noncomputable def sPIso : PIso MA MB where
  iso := sIso
  point := by
    change sFun MA.point = MB.point
    rw [pointB4]; rfl

/-! ### The hexagon seed itself, and the two E-links that get flipped -/

noncomputable abbrev MS : PointedMap := cpmap [.Y, .R 1, .Y, .R 2, .Y, .Y]

def ps : T3 := .icp (.icp (.icp (.icp (.icp (.icp true)))))
def n4s : T4 → T4 := ynode n3b ps

theorem pointS : (cpmap [.R 1, .Y, .R 2, .Y, .Y]).point = ps := by
  change (cpmap [.Y, .R 2, .Y, .Y]).map.ecpRPoint (.X : T3) 1 = ps
  exact ecpRPoint_one (by simp only [nodeB3]; rfl)

theorem nodeS (u : T4) : MS.map.node u = n4s u := by
  change (ecpNMap (ecpUMap (cpmap [.Y, .R 2, .Y, .Y]).map
    (cpmap [.R 1, .Y, .R 2, .Y, .Y]).point) .X).node u = _
  rw [pointS]
  exact ynode_eq nodeB3 ps u

theorem edgeS (u : T4) : MS.map.edge u = e4 u := yedge_eq edgeB3 _ u

/-- The first flipped E-link: the diagonal of the seed diamond. -/
def d1S : T4 := .icp (.icp (.icp (.icp Seed.dg)))

/-- The second flipped E-link: the diagonal at the other end of the strip. -/
def d2S : T4 := .icp (.icp .Xe)

/-- Instance search gives up at six nested `EcpDart`s, so the top level is given by hand. -/
instance instDecT4 : DecidableEq T4 :=
  @instDecidableEqEcpDart _ (@instDecidableEqEcpDart _ (inferInstance : DecidableEq T3))

/-- **The two flips are far apart in the seed.** -/
theorem apartS : MS.map.FlipApart d1S d2S := by
  show ∀ x ∈ MS.map.flipSupp d2S, ∀ y ∈ MS.map.flipSupp d1S, x ≠ y
  simp only [Hypermap.flipSupp, fa1, fa2, fed, fb1, fb2, nodeS, edgeS]
  decide

/-- `MS.Dart` is `T4`, but not syntactically, so the instance is repeated at that head. -/
local instance instDecMSDart : DecidableEq MS.Dart := instDecT4

/-- **The second flip is legal in the seed.** -/
theorem flipOK_d2S : MS.map.FlipOK d2S := by
  -- stated for a `Hypermap T4` so that the equations live in `T4` and `decide` applies
  -- (`MS.Dart` is `T4` only up to default-transparency unfolding)
  have key : ∀ G : Hypermap T4, (∀ u, G.node u = n4s u) → (∀ u, G.edge u = e4 u) →
      G.FlipOK d2S := by
    intro G hn he
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [fa1, fa2, fed, fb1, fb2, hn, he] <;> decide
  exact key MS.map nodeS edgeS

/-- The six ring darts of the seed. -/
def onRingS : T4 → Bool
  | .X => true
  | .icp .Xe => true
  | .icp (.icp (.icp .Xe)) => true
  | .icp (.icp (.icp (.icp .X))) => true
  | .icp (.icp (.icp (.icp (.icp .Xe)))) => true
  | .icp (.icp (.icp (.icp (.icp (.icp (.icp (.icp true))))))) => true
  | _ => false

theorem onRingS_node (u : T4) : onRingS (MS.map.node u) = true ↔ onRingS u = true := by
  rw [nodeS]
  rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _ | (_ | _)))))))) <;>
    decide

/-- **An E-link of the seed with `onRingS` false is off the ring.** -/
theorem offS {d : T4} (h : onRingS d = false) : d ∉ MS.cpring := fun hm =>
  Seed.not_cnode_of_inv (G := MS.map) (fun u => onRingS u = true) onRingS_node
    (x := MS.point) (y := d) (show onRingS (.X : T4) = true from rfl) (by simp [h])
    (mem_cpring.mp hm)

/-- **Both ends of both flips are off the ring of the seed.** -/
theorem offRing_d1S : OffRing MS d1S :=
  ⟨offS (by decide), offS (by rw [edgeS]; decide)⟩

theorem offRing_d2S : OffRing MS d2S :=
  ⟨offS (by decide), offS (by rw [edgeS]; decide)⟩

end Seed2
end FourColor

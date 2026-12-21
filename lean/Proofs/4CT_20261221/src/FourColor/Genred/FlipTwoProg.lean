import FourColor.Genred.FlipTwoReduce
import FourColor.Genred.FlipOKProg

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Two flips through a construction program

For the reducers G3, G4 the two flipped E-links lie in two triangle pairs with
no dart in common (`FlipApart`).  This file carries that apartness, and an isomorphism's
action on a flip, through the `U`, `N`, `Y`, `H` and `R` steps, so that apartness checked by
`decide` at the seed holds in every configuration built on it.

* `HIso.flipIso`: an isomorphism of hypermaps is an isomorphism of their flips.
* `flipSupp_map`, `flipApart_map`: the six darts a flip moves, and apartness, under a map.
* `FlipRel.apart_run`: apartness is kept by every configuration program.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

namespace Hypermap

section HIsoFlip
variable {D D' : Type*} [DecidableEq D] [DecidableEq D'] {G : Hypermap D} {G' : Hypermap D'}

namespace HIso

theorem swap_apply (i : HIso G G') (a b x : D) :
    i.e (Equiv.swap a b x) = Equiv.swap (i.e a) (i.e b) (i.e x) := by
  by_cases h1 : x = a
  · subst h1; simp
  by_cases h2 : x = b
  · subst h2; simp
  rw [Equiv.swap_apply_of_ne_of_ne h1 h2,
    Equiv.swap_apply_of_ne_of_ne (fun e => h1 (i.e.injective e))
      (fun e => h2 (i.e.injective e))]

theorem apex_fa1 (i : HIso G G') (d : D) : i.e (G.fa1 d) = G'.fa1 (i.e d) := i.node d

theorem apex_fa2 (i : HIso G G') (d : D) : i.e (G.fa2 d) = G'.fa2 (i.e d) := by
  show i.e (G.node (G.node d)) = G'.node (G'.node (i.e d))
  rw [i.node, i.node]

theorem apex_fed (i : HIso G G') (d : D) : i.e (G.fed d) = G'.fed (i.e d) := i.edge d

theorem apex_fb1 (i : HIso G G') (d : D) : i.e (G.fb1 d) = G'.fb1 (i.e d) := by
  show i.e (G.node (G.edge d)) = G'.node (G'.edge (i.e d))
  rw [i.node, i.edge]

theorem apex_fb2 (i : HIso G G') (d : D) : i.e (G.fb2 d) = G'.fb2 (i.e d) := by
  show i.e (G.node (G.node (G.edge d))) = G'.node (G'.node (G'.edge (i.e d)))
  rw [i.node, i.node, i.edge]

theorem flipSigma_eq (i : HIso G G') (d x : D) :
    i.e (G.flipSigma d x) = G'.flipSigma (i.e d) (i.e x) := by
  simp only [flipSigma, Perm.mul_apply, i.swap_apply, i.apex_fa1, i.apex_fa2, i.apex_fed,
    i.apex_fb1, i.apex_fb2]

/-- **An isomorphism of hypermaps is an isomorphism of their flips.** -/
def flipIso (i : HIso G G') (d : D) : HIso (G.flip d) (G'.flip (i.e d)) where
  e := i.e
  edge x := by rw [flip_edge, flip_edge, i.edge]
  node x := by
    rw [flip_node_apply, flip_node_apply, i.node, i.flipSigma_eq]

@[simp] theorem flipIso_e (i : HIso G G') (d : D) : (i.flipIso d).e = i.e := rfl

end HIso

end HIsoFlip

section SuppMap
variable {D E : Type*} [DecidableEq D] [DecidableEq E] {G : Hypermap D} {H : Hypermap E}
  {d d₁ d₂ : D} {f : D → E}

/-- The six darts a flip moves, under a map that respects `edge` at `d` and `node` on the two
nodes of `d`. -/
theorem flipSupp_map (he : H.edge (f d) = f (G.edge d))
    (hn : ∀ z, G.CNode d z ∨ G.CNode (G.edge d) z → H.node (f z) = f (G.node z)) :
    H.flipSupp (f d) = (G.flipSupp d).map f := by
  have c0 : G.CNode d d := Perm.SameCycle.refl _ _
  have b0 : G.CNode (G.edge d) (G.edge d) := Perm.SameCycle.refl _ _
  have q1 : H.fa1 (f d) = f (G.fa1 d) := hn _ (Or.inl c0)
  have q2 : H.fa2 (f d) = f (G.fa2 d) := by
    change H.node (H.node (f d)) = _
    rw [hn _ (Or.inl c0), hn _ (Or.inl c0.apply_right)]; rfl
  have q3 : H.fed (f d) = f (G.fed d) := he
  have q4 : H.fb1 (f d) = f (G.fb1 d) := by
    change H.node (H.edge (f d)) = _
    rw [he, hn _ (Or.inr b0)]; rfl
  have q5 : H.fb2 (f d) = f (G.fb2 d) := by
    change H.node (H.node (H.edge (f d))) = _
    rw [he, hn _ (Or.inr b0), hn _ (Or.inr b0.apply_right)]; rfl
  simp [flipSupp, q1, q2, q3, q4, q5]

/-- **Apartness under an injective map.** -/
theorem flipApart_map (hf : Function.Injective f)
    (h1 : H.flipSupp (f d₁) = (G.flipSupp d₁).map f)
    (h2 : H.flipSupp (f d₂) = (G.flipSupp d₂).map f)
    (ha : G.FlipApart d₁ d₂) : H.FlipApart (f d₁) (f d₂) := by
  intro x hx y hy
  rw [h2] at hx
  rw [h1] at hy
  obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
  obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
  exact fun e => ha x' hx' y' hy' (hf e)

end SuppMap

end Hypermap

namespace FlipRel
variable {M M₁ M₂ : PointedMap} {d₁ d₂ : M.Dart}

/-- The darts of one node of an off-ring E-link are off the ring. -/
theorem off_cnode (r : FlipRel M M₁ d₁) {z : M.Dart}
    (hz : M.map.CNode d₁ z ∨ M.map.CNode (M.map.edge d₁) z) : z ∉ M.cpring := by
  intro hm
  have hx := mem_cpring.mp hm
  rcases hz with hz | hz
  · exact r.c1 (hx.trans hz.symm)
  · exact r.c2 (hx.trans hz.symm)

/-- The six darts of an off-ring flip, after a `U` step. -/
theorem supp_ecpU (r : FlipRel M M₁ d₁) :
    M.ecpU.map.flipSupp (.icp d₁) = (M.map.flipSupp d₁).map EcpDart.icp := by
  refine flipSupp_map (G := M.map) (H := ecpUMap M.map M.point) (f := EcpDart.icp) rfl ?_
  intro z hz
  have hne : z ≠ M.map.node M.point := fun e =>
    r.off_cnode hz (e ▸ mem_cpring.mpr (Perm.SameCycle.refl _ _).apply_right)
  simp [ecpUNode, hne]

/-- The six darts of an off-ring flip, after an `N` step. -/
theorem supp_ecpN (r : FlipRel M M₁ d₁) :
    M.ecpN.map.flipSupp (.icp d₁) = (M.map.flipSupp d₁).map EcpDart.icp := by
  refine flipSupp_map (G := M.map) (H := ecpNMap M.map M.point) (f := EcpDart.icp) rfl ?_
  intro z hz
  have hne : z ≠ M.point := fun e =>
    r.off_cnode hz (e ▸ mem_cpring.mpr (Perm.SameCycle.refl _ _))
  have hne2 : M.map.node (M.map.node z) ≠ M.point := fun e =>
    r.off_cnode hz (mem_cpring_of_node2 e)
  simp [ecpNNode, hne, hne2]

theorem apart_ecpU (r₁ : FlipRel M M₁ d₁) (r₂ : FlipRel M M₂ d₂)
    (ha : M.map.FlipApart d₁ d₂) : M.ecpU.map.FlipApart (.icp d₁) (.icp d₂) :=
  flipApart_map EcpDart.icp_injective r₁.supp_ecpU r₂.supp_ecpU ha

theorem apart_ecpN (r₁ : FlipRel M M₁ d₁) (r₂ : FlipRel M M₂ d₂)
    (ha : M.map.FlipApart d₁ d₂) : M.ecpN.map.FlipApart (.icp d₁) (.icp d₂) :=
  flipApart_map EcpDart.icp_injective r₁.supp_ecpN r₂.supp_ecpN ha

theorem apart_step {cp cp₁ cp₂ : CProg} {d₁ d₂ : (cpmap cp).Dart} (s : CpStep) (hs : s.IsConfig)
    (r₁ : FlipRel (cpmap cp) (cpmap cp₁) d₁) (r₂ : FlipRel (cpmap cp) (cpmap cp₂) d₂)
    (ha : (cpmap cp).map.FlipApart d₁ d₂) :
    (cpmap (s :: cp)).map.FlipApart (injcpStep s cp d₁) (injcpStep s cp d₂) := by
  cases s with
  | R n => exact ha
  | Y => exact (r₁.ecpU).apart_ecpN (r₂.ecpU) (r₁.apart_ecpU r₂ ha)
  | H =>
      exact ((r₁.ecpU).ecpN).apart_ecpN ((r₂.ecpU).ecpN)
        ((r₁.ecpU).apart_ecpN (r₂.ecpU) (r₁.apart_ecpU r₂ ha))
  | R' => exact absurd hs (by simp [CpStep.IsConfig])
  | U => exact absurd hs (by simp [CpStep.IsConfig])
  | K => exact absurd hs (by simp [CpStep.IsConfig])
  | A => exact absurd hs (by simp [CpStep.IsConfig])

/-- **Apartness is kept by every configuration program.** -/
theorem apart_run : ∀ (cp1 : CProg) (_ : ∀ s ∈ cp1, s.IsConfig) {cp cp₁ cp₂ : CProg}
    {d₁ d₂ : (cpmap cp).Dart} (_ : FlipRel (cpmap cp) (cpmap cp₁) d₁)
    (_ : FlipRel (cpmap cp) (cpmap cp₂) d₂) (_ : (cpmap cp).map.FlipApart d₁ d₂),
    (cpmap (cp1.reverseAux cp)).map.FlipApart (injcp cp1 cp d₁) (injcp cp1 cp d₂)
  | [], _, _, _, _, _, _, _, _, ha => ha
  | s :: cp1, h1, _, _, _, _, _, r₁, r₂, ha =>
      apart_run cp1 (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
        (r₁.step s (h1 s (List.mem_cons_self ..))) (r₂.step s (h1 s (List.mem_cons_self ..)))
        (apart_step s (h1 s (List.mem_cons_self ..)) r₁ r₂ ha)

end FlipRel

end FourColor

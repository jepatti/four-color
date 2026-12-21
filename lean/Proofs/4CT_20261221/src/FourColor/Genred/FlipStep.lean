import FourColor.Genred.FlipPilot
import FourColor.CfMap

set_option autoImplicit false

/-!
# A flip away from the ring commutes with the construction steps

Step A2 of the chord-reducer route.  If the flipped E-link `d` has neither end on the
node cycle of the reference dart `x₀` (the ring), then flipping first and then doing a `U` or
`N` step is the same hypermap as doing the step and then flipping the image dart.
-/

namespace FourColor.Hypermap
open Equiv Equiv.Perm
variable {D : Type*} [Finite D] [DecidableEq D] (G : Hypermap D) (x₀ d : D)

/-- `flipSigma` only moves darts on the node cycles of `d` and `edge d`. -/
theorem flipSigma_fix {z : D} (h1 : ¬ G.CNode d z) (h2 : ¬ G.CNode (G.edge d) z) :
    G.flipSigma d z = z := by
  have e0 : z ≠ d := fun e => h1 (e ▸ Perm.SameCycle.refl _ _)
  have e1 : z ≠ G.fa1 d := fun e => h1 (e ▸ (Perm.SameCycle.refl _ _).apply_right)
  have e2 : z ≠ G.fa2 d := fun e => h1 (e ▸ (Perm.SameCycle.refl _ _).apply_right.apply_right)
  have e3 : z ≠ G.fed d := fun e => h2 (e ▸ Perm.SameCycle.refl _ _)
  have e4 : z ≠ G.fb1 d := fun e => h2 (e ▸ (Perm.SameCycle.refl _ _).apply_right)
  have e5 : z ≠ G.fb2 d := fun e => h2 (e ▸ (Perm.SameCycle.refl _ _).apply_right.apply_right)
  simp [flipSigma, swap_apply_def, e0, e1, e2, e3, e4, e5]


variable {G x₀ d}

private theorem ne_of_cnode {a b z : D} (ha : G.CNode x₀ a) (hb : G.CNode b z)
    (hx : ¬ G.CNode x₀ b) : z ≠ a := by
  rintro rfl
  exact hx (ha.trans hb.symm)

omit [Finite D] in
/-- `flipSigma` through an injection of dart types that carries the six darts. -/
theorem flipSigma_map {E : Type*} [DecidableEq E] {H : Hypermap E} {f : D → E} {e : E}
    (hf : Function.Injective f)
    (q1 : H.fa1 e = f (G.fa1 d)) (q2 : H.fa2 e = f (G.fa2 d)) (q3 : H.fed e = f (G.fed d))
    (q4 : H.fb1 e = f (G.fb1 d)) (q5 : H.fb2 e = f (G.fb2 d)) (q0 : e = f d) (u : E) :
    (∃ y, u = f y ∧ H.flipSigma e u = f (G.flipSigma d y)) ∨
      ((∀ y, u ≠ f y) ∧ H.flipSigma e u = u) := by
  subst q0
  by_cases hu : ∃ y, u = f y
  · obtain ⟨y, rfl⟩ := hu
    refine Or.inl ⟨y, rfl, ?_⟩
    simp only [flipSigma, q1, q2, q3, q4, q5, Perm.mul_apply, ← hf.swap_apply]
  · push Not at hu
    refine Or.inr ⟨hu, ?_⟩
    simp only [flipSigma, q1, q2, q3, q4, q5, Perm.mul_apply]
    repeat rw [swap_apply_of_ne_of_ne (hu _) (hu _)]

/-- **Flip commutes with a `U` step.** -/
theorem ecpUMap_flip (h1 : ¬ G.CNode x₀ d) (h2 : ¬ G.CNode x₀ (G.edge d)) :
    ecpUMap (G.flip d) x₀ = (ecpUMap G x₀).flip (.icp d) := by
  have r0 : G.CNode x₀ x₀ := Perm.SameCycle.refl _ _
  have r1 : G.CNode x₀ (G.node x₀) := r0.apply_right
  have c0 : G.CNode d d := Perm.SameCycle.refl _ _
  have c1 : G.CNode d (G.node d) := c0.apply_right
  have c2 : G.CNode d (G.node (G.node d)) := c1.apply_right
  have b0 : G.CNode (G.edge d) (G.edge d) := Perm.SameCycle.refl _ _
  have b1 : G.CNode (G.edge d) (G.node (G.edge d)) := b0.apply_right
  have b2 : G.CNode (G.edge d) (G.node (G.node (G.edge d))) := b1.apply_right
  have hfix : ∀ {z}, G.CNode x₀ z → G.flipSigma d z = z := fun {z} hz =>
    flipSigma_fix G d (fun hc => h1 (hz.trans hc.symm)) (fun hc => h2 (hz.trans hc.symm))
  have n0 := ne_of_cnode r1 c0 h1
  have n1 := ne_of_cnode r1 c1 h1
  have n3 := ne_of_cnode r1 b0 h2
  have n4 := ne_of_cnode r1 b1 h2
  have hs : ∀ u, (ecpUMap G x₀).flipSigma (.icp d) u = match u with
      | .X => .X | .Xe => .Xe | .icp y => .icp (G.flipSigma d y) := by
    have q1 : (ecpUMap G x₀).fa1 (.icp d) = .icp (G.fa1 d) := by
      simp [fa1, ecpUNode, n0]
    have q2 : (ecpUMap G x₀).fa2 (.icp d) = .icp (G.fa2 d) := by
      simp [fa2, ecpUNode, n0, n1]
    have q3 : (ecpUMap G x₀).fed (.icp d) = .icp (G.fed d) := by
      simp [fed, ecpEdge]
    have q4 : (ecpUMap G x₀).fb1 (.icp d) = .icp (G.fb1 d) := by
      simp [fb1, ecpUNode, ecpEdge, n3]
    have q5 : (ecpUMap G x₀).fb2 (.icp d) = .icp (G.fb2 d) := by
      simp [fb2, ecpUNode, ecpEdge, n3, n4]
    intro u
    exact flipSigma_map (f := EcpDart.icp) (fun _ _ e => by simpa using e) q1 q2 q3 q4 q5 rfl u
      |>.elim (fun ⟨y, hy, e⟩ => by subst hy; simpa using e)
        (fun ⟨hu, e⟩ => by
          cases u with
          | X => simpa using e
          | Xe => simpa using e
          | icp y => exact absurd rfl (hu y))
  have hn : (ecpUMap (G.flip d) x₀).node = ((ecpUMap G x₀).flip (.icp d)).node := by
    ext u
    rw [flip_node_apply, hs]
    cases u with
    | X => rfl
    | Xe =>
      simp only [ecpUMap_node, ecpUNode, flip_node_apply, hfix r0, hfix r1]
    | icp y =>
      simp only [ecpUMap_node, ecpUNode, flip_node_apply, hfix r0]
      by_cases hy : y = G.node x₀
      · subst hy; simp [hfix r1]
      · have : G.flipSigma d y ≠ G.node x₀ := by
          intro e; apply hy
          have := (G.flipSigma d).injective (e.trans (hfix r1).symm); exact this
        simp [hy, this]
  have he : (ecpUMap (G.flip d) x₀).edge = ((ecpUMap G x₀).flip (.icp d)).edge := by
    ext u; cases u <;> rfl
  refine Hypermap.ext he hn ?_
  have k1 := (ecpUMap (G.flip d) x₀).node_face_edge
  have k2 := ((ecpUMap G x₀).flip (.icp d)).node_face_edge
  rw [← hn, ← he] at k2
  have := k1.trans k2.symm
  simpa using this


/-- **Flip commutes with an `N` step.** -/
theorem ecpNMap_flip (h1 : ¬ G.CNode x₀ d) (h2 : ¬ G.CNode x₀ (G.edge d)) :
    ecpNMap (G.flip d) x₀ = (ecpNMap G x₀).flip (.icp d) := by
  have r0 : G.CNode x₀ x₀ := Perm.SameCycle.refl _ _
  have r1 : G.CNode x₀ (G.node x₀) := r0.apply_right
  have rm : G.CNode x₀ (G.node⁻¹ x₀) := (Perm.sameCycle_apply_right (f := G.node)).mp (by simpa using r0)
  have c0 : G.CNode d d := Perm.SameCycle.refl _ _
  have c1 : G.CNode d (G.node d) := c0.apply_right
  have c2 : G.CNode d (G.node (G.node d)) := c1.apply_right
  have c3 : G.CNode d (G.node (G.node (G.node d))) := c2.apply_right
  have b0 : G.CNode (G.edge d) (G.edge d) := Perm.SameCycle.refl _ _
  have b1 : G.CNode (G.edge d) (G.node (G.edge d)) := b0.apply_right
  have b2 : G.CNode (G.edge d) (G.node (G.node (G.edge d))) := b1.apply_right
  have b3 : G.CNode (G.edge d) (G.node (G.node (G.node (G.edge d)))) := b2.apply_right
  have hfix : ∀ {z}, G.CNode x₀ z → G.flipSigma d z = z := fun {z} hz =>
    flipSigma_fix G d (fun hc => h1 (hz.trans hc.symm)) (fun hc => h2 (hz.trans hc.symm))
  have hfixi : ∀ {z}, G.CNode x₀ z → (G.flipSigma d)⁻¹ z = z := fun {z} hz => by
    rw [Perm.inv_eq_iff_eq, hfix hz]
  have n0 := ne_of_cnode r0 c0 h1
  have n1 := ne_of_cnode r0 c1 h1
  have n2 := ne_of_cnode r0 c2 h1
  have n2' := ne_of_cnode r0 c3 h1
  have n3 := ne_of_cnode r0 b0 h2
  have n4 := ne_of_cnode r0 b1 h2
  have n5 := ne_of_cnode r0 b2 h2
  have n5' := ne_of_cnode r0 b3 h2
  have hs : ∀ u, (ecpNMap G x₀).flipSigma (.icp d) u = match u with
      | .X => .X | .Xe => .Xe | .icp y => .icp (G.flipSigma d y) := by
    have q1 : (ecpNMap G x₀).fa1 (.icp d) = .icp (G.fa1 d) := by
      simp [fa1, ecpNNode, n0, n2]
    have q2 : (ecpNMap G x₀).fa2 (.icp d) = .icp (G.fa2 d) := by
      simp [fa2, ecpNNode, n0, n1, n2, n2']
    have q3 : (ecpNMap G x₀).fed (.icp d) = .icp (G.fed d) := by
      simp [fed, ecpEdge]
    have q4 : (ecpNMap G x₀).fb1 (.icp d) = .icp (G.fb1 d) := by
      simp [fb1, ecpNNode, ecpEdge, n3, n5]
    have q5 : (ecpNMap G x₀).fb2 (.icp d) = .icp (G.fb2 d) := by
      simp [fb2, ecpNNode, ecpEdge, n3, n4, n5, n5']
    intro u
    exact flipSigma_map (f := EcpDart.icp) (fun _ _ e => by simpa using e) q1 q2 q3 q4 q5 rfl u
      |>.elim (fun ⟨y, hy, e⟩ => by subst hy; simpa using e)
        (fun ⟨hu, e⟩ => by
          cases u with
          | X => simpa using e
          | Xe => simpa using e
          | icp y => exact absurd rfl (hu y))
  have hni : (G.flip d).node⁻¹ x₀ = G.node⁻¹ x₀ := by
    rw [Perm.inv_eq_iff_eq, flip_node_apply, hfix rm]; simp
  have hnx : (G.flip d).node x₀ = G.node x₀ := by rw [flip_node_apply, hfix r0]
  have hn : (ecpNMap (G.flip d) x₀).node = ((ecpNMap G x₀).flip (.icp d)).node := by
    ext u
    rw [flip_node_apply, hs]
    cases u with
    | X => simp only [ecpNMap_node, ecpNNode, hni, hnx]
    | Xe => simp only [ecpNMap_node, ecpNNode, hni]
    | icp y =>
      simp only [ecpNMap_node, ecpNNode, flip_node_apply]
      have e1 : (G.flipSigma d y = x₀) ↔ y = x₀ := by
        constructor
        · intro e; exact (G.flipSigma d).injective (e.trans (hfix r0).symm)
        · rintro rfl; exact hfix r0
      have e2 : G.node (G.flipSigma d (G.node (G.flipSigma d y))) = x₀ ↔
          G.node (G.node (G.flipSigma d y)) = x₀ := by
        constructor
        · intro e
          have e' : G.flipSigma d (G.node (G.flipSigma d y)) = G.node⁻¹ x₀ := by
            rw [Perm.eq_inv_iff_eq, e]
          have := (G.flipSigma d).injective (e'.trans (hfix rm).symm)
          rw [this]; simp
        · intro e
          have e' : G.node (G.flipSigma d y) = G.node⁻¹ x₀ := by rw [Perm.eq_inv_iff_eq, e]
          rw [e', hfix rm]; simp
      simp only [e1, e2]
  have he : (ecpNMap (G.flip d) x₀).edge = ((ecpNMap G x₀).flip (.icp d)).edge := by
    ext u; cases u <;> rfl
  refine Hypermap.ext he hn ?_
  have k1 := (ecpNMap (G.flip d) x₀).node_face_edge
  have k2 := ((ecpNMap G x₀).flip (.icp d)).node_face_edge
  rw [← hn, ← he] at k2
  have := k1.trans k2.symm
  simpa using this

end FourColor.Hypermap

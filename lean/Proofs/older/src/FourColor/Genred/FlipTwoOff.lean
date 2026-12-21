import FourColor.Genred.FlipTwoProg

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Off-ring E-links through a construction program

`FlipRel.flipOK_run` and `FlipRel.apart_run` use a flip relation only for its two off-ring
facts.  For the reducers G3, G4 the second flipped E-link has no flip relation over the SAME
program (its diagonal presentation is a different one), so this file isolates the facts it
really needs: `OffRing M d` says neither end of `d` is on the ring of `M`, and that is kept by
every configuration step.  Hence legality of a flip and apartness of two flips both lift from
the seed with no isomorphism in sight.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

/-- Neither end of the E-link `d` is on the ring of `M`. -/
structure OffRing (M : PointedMap) (d : M.Dart) : Prop where
  off1 : d ∉ M.cpring
  off2 : M.map.edge d ∉ M.cpring

namespace OffRing
variable {M : PointedMap} {d : M.Dart}

theorem of_flipRel {Mf : PointedMap} (r : FlipRel M Mf d) : OffRing M d := ⟨r.off1, r.off2⟩

theorem c1 (o : OffRing M d) : ¬ M.map.CNode M.point d := fun h => o.off1 (mem_cpring.mpr h)
theorem c2 (o : OffRing M d) : ¬ M.map.CNode M.point (M.map.edge d) :=
  fun h => o.off2 (mem_cpring.mpr h)

theorem off_cnode (o : OffRing M d) {z : M.Dart}
    (hz : M.map.CNode d z ∨ M.map.CNode (M.map.edge d) z) : z ∉ M.cpring := by
  intro hm
  have hx := mem_cpring.mp hm
  rcases hz with hz | hz
  · exact o.c1 (hx.trans hz.symm)
  · exact o.c2 (hx.trans hz.symm)

private theorem mem_of_icp_mem_cpring_ecpN {D : Type*} [Finite D] [DecidableEq D]
    {G : Hypermap D} {x₀ z : D}
    (h : (.icp z : EcpDart D) ∈ (ecpNMap G x₀).cpring .X) : z ∈ G.cpring x₀ := by
  by_cases hl : G.LongCpring x₀
  · rw [cpring_ecpN_of_long G x₀ hl] at h
    simp only [List.mem_cons, EcpDart.icp.injEq, reduceCtorEq, List.mem_map, false_or] at h
    rcases h with rfl | ⟨a, ha, rfl⟩
    · exact mem_cpring.mpr (Perm.SameCycle.refl _ _).apply_right
    · exact List.mem_of_mem_drop ha
  · rw [cpring_ecpN_of_not_long G x₀ hl] at h
    simp at h

theorem ecpU (o : OffRing M d) : OffRing M.ecpU (.icp d) where
  off1 := fun h => o.off1 ((mem_cpring_ecpU_icp (G := M.map) (x₀ := M.point)).mp h)
  off2 := fun h => o.off2 ((mem_cpring_ecpU_icp (G := M.map) (x₀ := M.point)).mp h)

theorem ecpN (o : OffRing M d) : OffRing M.ecpN (.icp d) where
  off1 := fun h => o.off1 (mem_of_icp_mem_cpring_ecpN h)
  off2 := fun h => o.off2 (mem_of_icp_mem_cpring_ecpN h)

theorem ecpY (o : OffRing M d) : OffRing M.ecpY (.icp (.icp d)) := o.ecpU.ecpN
theorem ecpH (o : OffRing M d) : OffRing M.ecpH (.icp (.icp (.icp d))) := o.ecpY.ecpN

theorem ecpR (o : OffRing M d) (n : ℕ) : OffRing (M.ecpR n) d where
  off1 := fun h => o.off1 (mem_cpring_ecpR.mp h)
  off2 := fun h => o.off2 (mem_cpring_ecpR.mp h)

theorem step {cp : CProg} {d : (cpmap cp).Dart} (s : CpStep) (hs : s.IsConfig)
    (o : OffRing (cpmap cp) d) : OffRing (cpmap (s :: cp)) (injcpStep s cp d) := by
  cases s with
  | R n => exact o.ecpR n
  | Y => exact o.ecpY
  | H => exact o.ecpH
  | R' => exact absurd hs (by simp [CpStep.IsConfig])
  | U => exact absurd hs (by simp [CpStep.IsConfig])
  | K => exact absurd hs (by simp [CpStep.IsConfig])
  | A => exact absurd hs (by simp [CpStep.IsConfig])

/-- **Being off the ring is kept by every configuration program.** -/
theorem run : ∀ (cp1 : CProg) (_ : ∀ s ∈ cp1, s.IsConfig) {cp : CProg} {d : (cpmap cp).Dart}
    (_ : OffRing (cpmap cp) d), OffRing (cpmap (cp1.reverseAux cp)) (injcp cp1 cp d)
  | [], _, _, _, o => o
  | s :: cp1, h1, _, _, o =>
      run cp1 (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
        (o.step s (h1 s (List.mem_cons_self ..)))

end OffRing

namespace Hypermap

/-- The six darts a flip moves, after a `U` step, from off-ring facts alone. -/
theorem supp_ecpU' {M : PointedMap} {d : M.Dart} (o : OffRing M d) :
    M.ecpU.map.flipSupp (.icp d) = (M.map.flipSupp d).map EcpDart.icp := by
  refine flipSupp_map (G := M.map) (H := ecpUMap M.map M.point) (f := EcpDart.icp) rfl ?_
  intro z hz
  have hne : z ≠ M.map.node M.point := fun e =>
    o.off_cnode hz (e ▸ mem_cpring.mpr (Perm.SameCycle.refl _ _).apply_right)
  simp [ecpUNode, hne]

/-- The six darts a flip moves, after an `N` step, from off-ring facts alone. -/
theorem supp_ecpN' {M : PointedMap} {d : M.Dart} (o : OffRing M d) :
    M.ecpN.map.flipSupp (.icp d) = (M.map.flipSupp d).map EcpDart.icp := by
  refine flipSupp_map (G := M.map) (H := ecpNMap M.map M.point) (f := EcpDart.icp) rfl ?_
  intro z hz
  have hne : z ≠ M.point := fun e =>
    o.off_cnode hz (e ▸ mem_cpring.mpr (Perm.SameCycle.refl _ _))
  have hne2 : M.map.node (M.map.node z) ≠ M.point := fun e =>
    o.off_cnode hz (mem_cpring_of_node2 e)
  simp [ecpNNode, hne, hne2]

end Hypermap

namespace OffRing
variable {M : PointedMap} {d₁ d₂ : M.Dart}

theorem apart_ecpU (o₁ : OffRing M d₁) (o₂ : OffRing M d₂) (ha : M.map.FlipApart d₁ d₂) :
    M.ecpU.map.FlipApart (.icp d₁) (.icp d₂) :=
  flipApart_map EcpDart.icp_injective (supp_ecpU' o₁) (supp_ecpU' o₂) ha

theorem apart_ecpN (o₁ : OffRing M d₁) (o₂ : OffRing M d₂) (ha : M.map.FlipApart d₁ d₂) :
    M.ecpN.map.FlipApart (.icp d₁) (.icp d₂) :=
  flipApart_map EcpDart.icp_injective (supp_ecpN' o₁) (supp_ecpN' o₂) ha

theorem apart_step {cp : CProg} {d₁ d₂ : (cpmap cp).Dart} (s : CpStep) (hs : s.IsConfig)
    (o₁ : OffRing (cpmap cp) d₁) (o₂ : OffRing (cpmap cp) d₂)
    (ha : (cpmap cp).map.FlipApart d₁ d₂) :
    (cpmap (s :: cp)).map.FlipApart (injcpStep s cp d₁) (injcpStep s cp d₂) := by
  cases s with
  | R n => exact ha
  | Y => exact apart_ecpN o₁.ecpU o₂.ecpU (apart_ecpU o₁ o₂ ha)
  | H =>
      exact apart_ecpN o₁.ecpU.ecpN o₂.ecpU.ecpN
        (apart_ecpN o₁.ecpU o₂.ecpU (apart_ecpU o₁ o₂ ha))
  | R' => exact absurd hs (by simp [CpStep.IsConfig])
  | U => exact absurd hs (by simp [CpStep.IsConfig])
  | K => exact absurd hs (by simp [CpStep.IsConfig])
  | A => exact absurd hs (by simp [CpStep.IsConfig])

/-- **Apartness lifts from the seed through every configuration program.** -/
theorem apart_run : ∀ (cp1 : CProg) (_ : ∀ s ∈ cp1, s.IsConfig) {cp : CProg}
    {d₁ d₂ : (cpmap cp).Dart} (_ : OffRing (cpmap cp) d₁) (_ : OffRing (cpmap cp) d₂)
    (_ : (cpmap cp).map.FlipApart d₁ d₂),
    (cpmap (cp1.reverseAux cp)).map.FlipApart (injcp cp1 cp d₁) (injcp cp1 cp d₂)
  | [], _, _, _, _, _, _, ha => ha
  | s :: cp1, h1, _, _, _, o₁, o₂, ha =>
      apart_run cp1 (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
        (o₁.step s (h1 s (List.mem_cons_self ..))) (o₂.step s (h1 s (List.mem_cons_self ..)))
        (apart_step s (h1 s (List.mem_cons_self ..)) o₁ o₂ ha)

/-- A legal flip stays legal after a `U` step. -/
theorem flipOK_ecpU' {M : PointedMap} {d : M.Dart} (o : OffRing M d) (h : M.map.FlipOK d) :
    M.ecpU.map.FlipOK (.icp d) := by
  refine flipOK_map (G := M.map) (H := ecpUMap M.map M.point) (f := EcpDart.icp)
    EcpDart.icp_injective rfl ?_ h
  intro z hz
  have hne : z ≠ M.map.node M.point := fun e =>
    o.off_cnode hz (e ▸ mem_cpring.mpr (Perm.SameCycle.refl _ _).apply_right)
  simp [ecpUNode, hne]

/-- A legal flip stays legal after an `N` step. -/
theorem flipOK_ecpN' {M : PointedMap} {d : M.Dart} (o : OffRing M d) (h : M.map.FlipOK d) :
    M.ecpN.map.FlipOK (.icp d) := by
  refine flipOK_map (G := M.map) (H := ecpNMap M.map M.point) (f := EcpDart.icp)
    EcpDart.icp_injective rfl ?_ h
  intro z hz
  have hne : z ≠ M.point := fun e =>
    o.off_cnode hz (e ▸ mem_cpring.mpr (Perm.SameCycle.refl _ _))
  have hne2 : M.map.node (M.map.node z) ≠ M.point := fun e =>
    o.off_cnode hz (mem_cpring_of_node2 e)
  simp [ecpNNode, hne, hne2]

theorem flipOK_step' {cp : CProg} {d : (cpmap cp).Dart} (s : CpStep) (hs : s.IsConfig)
    (o : OffRing (cpmap cp) d) (h : (cpmap cp).map.FlipOK d) :
    (cpmap (s :: cp)).map.FlipOK (injcpStep s cp d) := by
  cases s with
  | R n => exact h
  | Y => exact flipOK_ecpN' o.ecpU (flipOK_ecpU' o h)
  | H => exact flipOK_ecpN' o.ecpU.ecpN (flipOK_ecpN' o.ecpU (flipOK_ecpU' o h))
  | R' => exact absurd hs (by simp [CpStep.IsConfig])
  | U => exact absurd hs (by simp [CpStep.IsConfig])
  | K => exact absurd hs (by simp [CpStep.IsConfig])
  | A => exact absurd hs (by simp [CpStep.IsConfig])

/-- **A legal flip stays legal through every configuration program.** -/
theorem flipOK_run : ∀ (cp1 : CProg) (_ : ∀ s ∈ cp1, s.IsConfig) {cp : CProg}
    {d : (cpmap cp).Dart} (_ : OffRing (cpmap cp) d) (_ : (cpmap cp).map.FlipOK d),
    (cpmap (cp1.reverseAux cp)).map.FlipOK (injcp cp1 cp d)
  | [], _, _, _, _, hf => hf
  | s :: cp1, h1, _, _, o, hf =>
      flipOK_run cp1 (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
        (o.step s (h1 s (List.mem_cons_self ..))) (flipOK_step' s (h1 s (List.mem_cons_self ..)) o hf)

end OffRing

end FourColor

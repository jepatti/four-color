import FourColor.Genred.FlipSeed

set_option autoImplicit false

/-!
# The flip stays legal through a configuration program

`FlipOK` (two triangular nodes, six distinct darts) is carried by any injection of dart types
that commutes with `node` on the two node cycles and with `edge` at `d`; the construction steps
are such injections when `d` is off the ring.  With the seed (`Seed.flipOK_dg`) this gives
`FlipOK` at the image of the seed diagonal in every configuration built on the diamond.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

section Map
variable {D E : Type*} [DecidableEq D] [DecidableEq E] {G : Hypermap D} {H : Hypermap E}
  {d : D} {f : D → E}

theorem flipOK_map (hf : Function.Injective f) (he : H.edge (f d) = f (G.edge d))
    (hn : ∀ z, G.CNode d z ∨ G.CNode (G.edge d) z → H.node (f z) = f (G.node z))
    (h : G.FlipOK d) : H.FlipOK (f d) := by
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [q2]
    exact (hn (G.fa2 d) (Or.inl c0.apply_right.apply_right)).trans (congrArg f h.n1)
  · rw [q5, q3]
    exact (hn (G.fb2 d) (Or.inr b0.apply_right.apply_right)).trans (congrArg f h.n2)
  · rw [q1]; exact hf.ne h.h1
  · rw [q2]; exact hf.ne h.h2
  · rw [q3]; exact hf.ne h.h3
  · rw [q4]; exact hf.ne h.h4
  · rw [q5]; exact hf.ne h.h5
  · rw [q1, q2]; exact hf.ne h.h6
  · rw [q1, q3]; exact hf.ne h.h7
  · rw [q1, q4]; exact hf.ne h.h8
  · rw [q1, q5]; exact hf.ne h.h9
  · rw [q2, q3]; exact hf.ne h.h10
  · rw [q2, q4]; exact hf.ne h.h11
  · rw [q2, q5]; exact hf.ne h.h12
  · rw [q3, q4]; exact hf.ne h.h13
  · rw [q3, q5]; exact hf.ne h.h14
  · rw [q4, q5]; exact hf.ne h.h15

end Map

namespace FlipRel
variable {M Mf : PointedMap} {d : M.Dart}

private theorem off_of (r : FlipRel M Mf d) {z : M.Dart}
    (hz : M.map.CNode d z ∨ M.map.CNode (M.map.edge d) z) : z ∉ M.cpring := by
  intro hm
  have hx := mem_cpring.mp hm
  rcases hz with hz | hz
  · exact r.c1 (hx.trans hz.symm)
  · exact r.c2 (hx.trans hz.symm)

theorem flipOK_ecpU (r : FlipRel M Mf d) (h : M.map.FlipOK d) :
    M.ecpU.map.FlipOK (.icp d) := by
  refine flipOK_map (G := M.map) (H := ecpUMap M.map M.point) (f := EcpDart.icp)
    EcpDart.icp_injective rfl ?_ h
  intro z hz
  have hne : z ≠ M.map.node M.point := fun e =>
    r.off_of hz (e ▸ mem_cpring.mpr (Perm.SameCycle.refl _ _).apply_right)
  simp [ecpUNode, hne]

theorem flipOK_ecpN (r : FlipRel M Mf d) (h : M.map.FlipOK d) :
    M.ecpN.map.FlipOK (.icp d) := by
  refine flipOK_map (G := M.map) (H := ecpNMap M.map M.point) (f := EcpDart.icp)
    EcpDart.icp_injective rfl ?_ h
  intro z hz
  have hne : z ≠ M.point := fun e =>
    r.off_of hz (e ▸ mem_cpring.mpr (Perm.SameCycle.refl _ _))
  have hne2 : M.map.node (M.map.node z) ≠ M.point := fun e =>
    r.off_of hz (mem_cpring_of_node2 e)
  simp [ecpNNode, hne, hne2]

theorem flipOK_step {cp cpf : CProg} {d : (cpmap cp).Dart} (s : CpStep) (hs : s.IsConfig)
    (r : FlipRel (cpmap cp) (cpmap cpf) d) (h : (cpmap cp).map.FlipOK d) :
    (cpmap (s :: cp)).map.FlipOK (injcpStep s cp d) := by
  cases s with
  | R n => exact h
  | Y => exact r.ecpU.flipOK_ecpN (r.flipOK_ecpU h)
  | H => exact r.ecpY.flipOK_ecpN (r.ecpU.flipOK_ecpN (r.flipOK_ecpU h))
  | R' => exact absurd hs (by simp [CpStep.IsConfig])
  | U => exact absurd hs (by simp [CpStep.IsConfig])
  | K => exact absurd hs (by simp [CpStep.IsConfig])
  | A => exact absurd hs (by simp [CpStep.IsConfig])

theorem flipOK_run : ∀ (cp1 : CProg) (h1 : ∀ s ∈ cp1, s.IsConfig) {cp cpf : CProg}
    {d : (cpmap cp).Dart} (_ : FlipRel (cpmap cp) (cpmap cpf) d)
    (_ : (cpmap cp).map.FlipOK d), (cpmap (cp1.reverseAux cp)).map.FlipOK (injcp cp1 cp d)
  | [], _, _, _, _, _, h => h
  | s :: cp1, h1, _, _, _, r, h =>
      flipOK_run cp1 (fun t ht => h1 t (List.mem_cons_of_mem _ ht))
        (r.step s (h1 s (List.mem_cons_self ..))) (r.flipOK_step s (h1 s (List.mem_cons_self ..)) h)

end FlipRel

namespace Seed

theorem flipOK_dg : GD.FlipOK dg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [fa1, fa2, fed, fb1, fb2, GD_node, GD_edge] <;> decide

/-- The flip is legal at the image of the seed diagonal in every configuration built on the
diamond. -/
theorem flipOK_prog (cp1 : CProg) (h : ∀ s ∈ cp1, s.IsConfig) :
    (cpmap (cp1.reverseAux [.Y, .Y])).map.FlipOK (injcp cp1 [.Y, .Y] dg) :=
  seedRel.flipOK_run cp1 h flipOK_dg

end Seed
end FourColor

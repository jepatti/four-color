import FourColorGeometry.Flip.FlipReduce

/-!
# Dart identification in an embedded configuration (GENERAL TOOLS)

For a configuration `Gc` embedded in a minimal counter-example `Gm`:
* `kernel_double_dart`: two kernel darts with the same pair of faces (same orientation) are
  equal (the port's `double_dart` in `Gm`, pulled back along the embedding).
* `kernel_no_digon_end`: a kernel edge's two ends never have the same third face
  (else `Gm` would have a face of arity ≤ 2).
-/

set_option autoImplicit false

namespace FourColor
namespace Hypermap

section EmbedDarts

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- Faces are preserved forwards for a kernel dart and an off-ring dart. -/
theorem cface_embed_of (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {x w : Dc} (hkx : Gc.Kernel rc x)
    (hw : w ∉ rc) (hf : Gc.CFace x w) : Gm.CFace (embed Gc Gm rc h x) (embed Gc Gm rc h w) := by
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hbridgem : Gm.Bridgeless := hmin.bridgeless
  have hconnm : Gm.Connected := hmin.connected
  have hBm : Gm.BirkhoffRings := hmin.birkhoffRings
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hpentm : Gm.Pentagonal := hmin.pentagonal
  exact (cface_embed_iff hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
    (embdd_inj hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre) hkx hw).mpr hf

/-- **Kernel double darts.** -/
theorem kernel_double_dart (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {x y : Dc}
    (hkx : Gc.Kernel rc x) (hy : y ∉ rc) (hkex : Gc.Kernel rc (Gc.edge x)) (hey : Gc.edge y ∉ rc)
    (hf : Gc.CFace x y) (he : Gc.CFace (Gc.edge x) (Gc.edge y)) : x = y := by
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hbridgem : Gm.Bridgeless := hmin.bridgeless
  have hconnm : Gm.Connected := hmin.connected
  have hBm : Gm.BirkhoffRings := hmin.birkhoffRings
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hpentm : Gm.Pentagonal := hmin.pentagonal
  have h1 := cface_embed_of hemb hmin hpre hkx hy hf
  have h2 := cface_embed_of hemb hmin hpre hkex hey he
  rw [embedE hemb hplainm hcubm hpre, embedE hemb hplainm hcubm hpre] at h2
  have := double_dart hplanm hplainm hbridgem hcubm hBm h1 h2
  exact embed_inj hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
    (not_mem_of_kernel hkx) hy this

/-- In a cubic map, the two ends of an edge with the same third face give a face of arity ≤ 2. -/
theorem face_face_of_ends (hplan : Gm.Planar) (hplain : Gm.Plain) (hbridge : Gm.Bridgeless)
    (hcub : Gm.Cubic) (hB : Gm.BirkhoffRings) (a : Dm)
    (hcf : Gm.CFace (Gm.node a) (Gm.node (Gm.edge a))) : Gm.face (Gm.face a) = a := by
  have hu : Gm.CFace (Gm.edge (Gm.node a)) a := cface_edge_node Gm a
  have hv : Gm.CFace a (Gm.node (Gm.node (Gm.edge a))) := by
    have := cface_edge_node Gm (Gm.node (Gm.node (Gm.edge a)))
    rwa [hcub.node_node_node, hplain.edge_edge] at this
  have he1 : Gm.edge (Gm.edge (Gm.node a)) = Gm.node a := hplain.edge_edge _
  have he2 : Gm.CFace (Gm.edge (Gm.node (Gm.node (Gm.edge a)))) (Gm.node (Gm.edge a)) :=
    cface_edge_node Gm _
  have huv := double_dart hplan hplain hbridge hcub hB (hu.trans hv)
    (by rw [he1]; exact hcf.trans he2.symm)
  -- face a = u, face u = a
  have hfa : Gm.face a = Gm.edge (Gm.node a) := by
    have e : a = Gm.edge (Gm.node (Gm.node (Gm.node (Gm.edge a)))) := by
      rw [hcub.node_node_node, hplain.edge_edge]
    conv_lhs => rw [e]
    rw [Gm.nodeK, huv]
  rw [hfa, Gm.nodeK]

/-- **No digon end.** A kernel edge's two ends have different third faces. -/
theorem kernel_no_digon_end (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {e : Dc} (he : e ∉ rc)
    (hee : Gc.edge e ∉ rc) (hkn : Gc.Kernel rc (Gc.node e)) (hnr : Gc.node (Gc.edge e) ∉ rc)
    (hcf : Gc.CFace (Gc.node e) (Gc.node (Gc.edge e))) : False := by
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hbridgem : Gm.Bridgeless := hmin.bridgeless
  have hBm : Gm.BirkhoffRings := hmin.birkhoffRings
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hpentm : Gm.Pentagonal := hmin.pentagonal
  have hm := cface_embed_of hemb hmin hpre hkn hnr hcf
  rw [embedN hemb hplainm hcubm hpre he, embedN hemb hplainm hcubm hpre hee,
    embedE hemb hplainm hcubm hpre] at hm
  have h2 := face_face_of_ends hplanm hplainm hbridgem hcubm hBm _ hm
  have hp : Function.IsPeriodicPt Gm.face 2 (embed Gc Gm rc h e) := by
    show (Gm.face)^[2] _ = _
    simpa using h2
  have hle := Function.IsPeriodicPt.minimalPeriod_le (by norm_num) hp
  have := hpentm (embed Gc Gm rc h e)
  unfold arity at this
  omega

end EmbedDarts

end Hypermap
end FourColor

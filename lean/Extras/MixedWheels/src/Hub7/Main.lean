import Hub7.RedW1
import Hub7.RedW2
import Hub7.RedW3
import Hub7.RedW4
import Hub7.RedW5
import Hub7.RedW6
import Hub7.RedW7
import Hub7.RedW8
import FourColorGeometry.MW.MWRows

/-! # Hub 7 ringed by pentagons and hexagons (Mayer A10)

The eight wheels of `Hub7.Configs` (hub degree 7; neighbors, in cyclic order, `6555656`, `6555665`,
`6555666`, `6556565`, `6556566`, `6556665`, `6556656`, `6565656`) are reducible by their bulk certificates, so
none of them embeds in a minimal counter-example.  With the block-word theorem (`MW.not_embed_mixed`), the gap
wheel (`PG`), the two-hexagon wheels (`TH`, `TH2`, `TH3`) this covers every vertex of degree 7 whose neighbors
have degrees 5 and 6, except those with at most one pentagon neighbor or exactly two non-adjacent ones. -/

namespace FourColor
namespace TH4

open Hypermap FourColor.Hub7

def hub7Wheels : List Config := [hW1, hW2, hW3, hW4, hW5, hW6, hW7, hW8]

theorem hub7_reducible : ∀ cf ∈ hub7Wheels, CfReducible cf := by
  intro cf hcf
  simp only [hub7Wheels, List.mem_cons, List.not_mem_nil, or_false] at hcf
  rcases hcf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bulk.Hub7W1.cred
  · exact Bulk.Hub7W2.cred
  · exact Bulk.Hub7W3.cred
  · exact Bulk.Hub7W4.cred
  · exact Bulk.Hub7W5.cred
  · exact Bulk.Hub7W6.cred
  · exact Bulk.Hub7W7.cred
  · exact Bulk.Hub7W8.cred

/-- **None of the eight hub-7 wheels embeds in a minimal counter-example.** -/
theorem not_embed_hub7 {cf : Config} (hcf : cf ∈ hub7Wheels)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) : False := by
  have hred := hub7_reducible cf hcf
  simp only [hub7Wheels, List.mem_cons, List.not_mem_nil, or_false] at hcf
  rcases hcf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact not_embed_reducible (MW.embeddable_mw (by simp)) hmin hpre hred

end TH4
end FourColor


import Ring14.RedW1
import Ring14.RedW2
import Ring14.RedW3
import Ring14.RedW4
import Ring14.RedW5
import Ring14.RedW6
import Ring14.RedW7
import Ring14.RedW8
import Ring14.RedW9
import Ring14.RedW10
import Ring14.RedW11
import Ring14.RedW12
import Ring14.RedW13
import Ring14.RedW14
import Ring14.RedW15
import Ring14.RedW16
import Ring14.RedW17
import Ring14.RedW18
import Ring14.RedW19
import Ring14.RedW20
import Ring14.RedW21
import Ring14.RedW22
import Ring14.RedW23
import Ring14.RedW24
import Ring14.RedW25
import Ring14.RedW26
import Ring14.RedW27
import Ring14.RedW28
import Ring14.RedW29
import Ring14.RedW30
import Ring14.RedW31
import Ring14.RedW32
import Ring14.RedW33
import Ring14.RedW34
import Ring14.RedW35
import Ring14.RedW36
import Ring14.RedW37
import Ring14.RedW38
import Ring14.RedW39
import Ring14.RedW40
import Ring14.RedW41
import Ring14.RedW42
import Ring14.RedW43
import Ring14.RedW44
import Ring14.RedW45
import Ring14.RedW46
import Ring14.RedW47
import Ring14.RedW48
import Ring14.RedW49
import Ring14.RedW50
import Ring14.RedW51
import FourColorGeometry.MW.MWRows

/-! # Every D-reducible wheel up to ring 14

The fifty-one wheels of `Ring14.Configs` (a hub of degree 5 to 11 ringed by pentagons and hexagons, ring size at most
14, two or more odd runs of pentagons) are reducible by their bulk certificates, so none of them embeds in a minimal
counter-example. With the families of this package and the hub-5 all-hexagon wheel W5 (`Extras/WinnMayer`,
`not_embed_cfW5`) this covers every wheel of pentagons and hexagons with ring size at most 14 except the all-hexagon
wheel 7:6^7, which is not D-reducible. Nothing is claimed for larger rings. -/

namespace FourColor
namespace Ring14

open Hypermap

def ring14Wheels : List Config := [hW1, hW2, hW3, hW4, hW5, hW6, hW7, hW8, hW9, hW10, hW11, hW12, hW13, hW14, hW15, hW16, hW17, hW18, hW19, hW20, hW21, hW22, hW23, hW24, hW25, hW26, hW27, hW28, hW29, hW30, hW31, hW32, hW33, hW34, hW35, hW36, hW37, hW38, hW39, hW40, hW41, hW42, hW43, hW44, hW45, hW46, hW47, hW48, hW49, hW50, hW51]

theorem ring14_reducible : ∀ cf ∈ ring14Wheels, CfReducible cf := by
  intro cf hcf
  simp only [ring14Wheels, List.mem_cons, List.not_mem_nil, or_false] at hcf
  rcases hcf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Bulk.Ring14W1.cred
  · exact Bulk.Ring14W2.cred
  · exact Bulk.Ring14W3.cred
  · exact Bulk.Ring14W4.cred
  · exact Bulk.Ring14W5.cred
  · exact Bulk.Ring14W6.cred
  · exact Bulk.Ring14W7.cred
  · exact Bulk.Ring14W8.cred
  · exact Bulk.Ring14W9.cred
  · exact Bulk.Ring14W10.cred
  · exact Bulk.Ring14W11.cred
  · exact Bulk.Ring14W12.cred
  · exact Bulk.Ring14W13.cred
  · exact Bulk.Ring14W14.cred
  · exact Bulk.Ring14W15.cred
  · exact Bulk.Ring14W16.cred
  · exact Bulk.Ring14W17.cred
  · exact Bulk.Ring14W18.cred
  · exact Bulk.Ring14W19.cred
  · exact Bulk.Ring14W20.cred
  · exact Bulk.Ring14W21.cred
  · exact Bulk.Ring14W22.cred
  · exact Bulk.Ring14W23.cred
  · exact Bulk.Ring14W24.cred
  · exact Bulk.Ring14W25.cred
  · exact Bulk.Ring14W26.cred
  · exact Bulk.Ring14W27.cred
  · exact Bulk.Ring14W28.cred
  · exact Bulk.Ring14W29.cred
  · exact Bulk.Ring14W30.cred
  · exact Bulk.Ring14W31.cred
  · exact Bulk.Ring14W32.cred
  · exact Bulk.Ring14W33.cred
  · exact Bulk.Ring14W34.cred
  · exact Bulk.Ring14W35.cred
  · exact Bulk.Ring14W36.cred
  · exact Bulk.Ring14W37.cred
  · exact Bulk.Ring14W38.cred
  · exact Bulk.Ring14W39.cred
  · exact Bulk.Ring14W40.cred
  · exact Bulk.Ring14W41.cred
  · exact Bulk.Ring14W42.cred
  · exact Bulk.Ring14W43.cred
  · exact Bulk.Ring14W44.cred
  · exact Bulk.Ring14W45.cred
  · exact Bulk.Ring14W46.cred
  · exact Bulk.Ring14W47.cred
  · exact Bulk.Ring14W48.cred
  · exact Bulk.Ring14W49.cred
  · exact Bulk.Ring14W50.cred
  · exact Bulk.Ring14W51.cred

/-- **None of the fifty-one wheels up to ring 14 embeds in a minimal counter-example.** -/
theorem not_embed_ring14 {cf : Config} (hcf : cf ∈ ring14Wheels)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) : False := by
  have hred := ring14_reducible cf hcf
  simp only [ring14Wheels, List.mem_cons, List.not_mem_nil, or_false] at hcf
  rcases hcf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact not_embed_reducible (MW.embeddable_mw (by simp)) hmin hpre hred

end Ring14
end FourColor

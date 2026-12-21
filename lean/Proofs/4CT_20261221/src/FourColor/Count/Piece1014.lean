import FourColor.Count.Piece1014O0
import FourColor.Count.Piece1014O1
import FourColor.Count.Piece1014O2
import FourColor.Count.Piece1014O3
import FourColor.Count.Piece1014O4
import FourColor.Count.Piece1014O5
import FourColor.Count.Piece1014O6
import FourColor.Count.Piece1014O7
import FourColor.Count.Piece1014O8
import FourColor.Count.Piece1014O9
import FourColor.Count.Piece1014C0
import FourColor.Count.Piece1014C1
import FourColor.Count.Piece1014C2
import FourColor.Count.Piece1014C3
import FourColor.Count.Piece1014C4
import FourColor.Count.Piece1014V0
import FourColor.Count.Piece1014V1
import FourColor.Count.Piece1014V2
import FourColor.Count.Piece1014V3
import FourColor.Count.Piece1014V4
import FourColor.Count.Piece1014KC
import FourColor.Count.Piece1014K

/-! Block-count reducibility of a piece, checked in prefix chunks. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FourColor
namespace Count
namespace Piece1014

open Hypermap

theorem orbCheck_P : orbCheck 10 ktP wtP = true := by
  refine orbCheck_of_prefixes 6 (by decide) (all_of_flatten _ gblocks _ (by decide +kernel) ?_)
  intro b hb
  simp only [gblocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact orb0
  · exact orb1
  · exact orb2
  · exact orb3
  · exact orb4
  · exact orb5
  · exact orb6
  · exact orb7
  · exact orb8
  · exact orb9
  · exact orb10
  · exact orb11
  · exact orb12
  · exact orb13
  · exact orb14
  · exact orb15
  · exact orb16
  · exact orb17
  · exact orb18
  · exact orb19
  · exact orb20
  · exact orb21
  · exact orb22
  · exact orb23
  · exact orb24
  · exact orb25
  · exact orb26
  · exact orb27
  · exact orb28
  · exact orb29

theorem clsCheck_P : clsCheck 10 ktP cctP wtP = true := by
  refine clsCheck_of_prefixes 4 (by decide) (all_of_flatten _ tblocks _ (by decide +kernel) ?_)
  intro b hb
  simp only [tblocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cls0
  · exact cls1
  · exact cls2
  · exact cls3
  · exact cls4
  · exact cls5
  · exact cls6
  · exact cls7
  · exact cls8
  · exact cls9
  · exact cls10
  · exact cls11
  · exact cls12
  · exact cls13

theorem countReducible_cfP : CountReducible (cfmap cfP).map (cfring cfP) (cfcontract cfP) :=
  count_check_sound cctP_eq hco wtP orbCheck_P clsCheck_P

/-- **This piece does not embed in a minimal counterexample.** -/
theorem not_embed {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfP).Dart → Dm}
    (hemb : (cfmap cfP).map.Embeddable (cfring cfP)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfP).map Gm h {z | (cfmap cfP).map.Kernel (cfring cfP) z}) :
    False :=
  not_embed_count_reducible hemb hmin hpre countReducible_cfP

end Piece1014
end Count
end FourColor

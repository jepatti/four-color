import FourColor.Count.Piece553O0
import FourColor.Count.Piece553O1
import FourColor.Count.Piece553O2
import FourColor.Count.Piece553O3
import FourColor.Count.Piece553O4
import FourColor.Count.Piece553O5
import FourColor.Count.Piece553O6
import FourColor.Count.Piece553O7
import FourColor.Count.Piece553O8
import FourColor.Count.Piece553O9
import FourColor.Count.Piece553O10
import FourColor.Count.Piece553O11
import FourColor.Count.Piece553O12
import FourColor.Count.Piece553O13
import FourColor.Count.Piece553O14
import FourColor.Count.Piece553O15
import FourColor.Count.Piece553O16
import FourColor.Count.Piece553O17
import FourColor.Count.Piece553O18
import FourColor.Count.Piece553O19
import FourColor.Count.Piece553O20
import FourColor.Count.Piece553O21
import FourColor.Count.Piece553O22
import FourColor.Count.Piece553O23
import FourColor.Count.Piece553O24
import FourColor.Count.Piece553O25
import FourColor.Count.Piece553O26
import FourColor.Count.Piece553O27
import FourColor.Count.Piece553O28
import FourColor.Count.Piece553O29
import FourColor.Count.Piece553O30
import FourColor.Count.Piece553O31
import FourColor.Count.Piece553O32
import FourColor.Count.Piece553O33
import FourColor.Count.Piece553O34
import FourColor.Count.Piece553O35
import FourColor.Count.Piece553C0
import FourColor.Count.Piece553C1
import FourColor.Count.Piece553C2
import FourColor.Count.Piece553C3
import FourColor.Count.Piece553C4
import FourColor.Count.Piece553C5
import FourColor.Count.Piece553C6
import FourColor.Count.Piece553C7
import FourColor.Count.Piece553C8
import FourColor.Count.Piece553C9
import FourColor.Count.Piece553C10
import FourColor.Count.Piece553C11
import FourColor.Count.Piece553C12
import FourColor.Count.Piece553C13
import FourColor.Count.Piece553V0
import FourColor.Count.Piece553V1
import FourColor.Count.Piece553V2
import FourColor.Count.Piece553V3
import FourColor.Count.Piece553V4
import FourColor.Count.Piece553V5
import FourColor.Count.Piece553V6
import FourColor.Count.Piece553V7
import FourColor.Count.Piece553V8
import FourColor.Count.Piece553V9
import FourColor.Count.Piece553V10
import FourColor.Count.Piece553V11
import FourColor.Count.Piece553V12
import FourColor.Count.Piece553V13
import FourColor.Count.Piece553KC
import FourColor.Count.Piece553K

/-! Block-count reducibility of a piece, checked in prefix chunks. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace FourColor
namespace Count
namespace Piece553

open Hypermap

theorem orbCheck_P : orbCheck 11 ktP wtP = true := by
  refine orbCheck_of_prefixes 6 (by decide) (all_of_flatten _ gblocks _ (by decide +kernel) ?_)
  intro b hb
  simp only [gblocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact orb30
  · exact orb31
  · exact orb32
  · exact orb33
  · exact orb34
  · exact orb35
  · exact orb36
  · exact orb37
  · exact orb38
  · exact orb39
  · exact orb40
  · exact orb41
  · exact orb42
  · exact orb43
  · exact orb44
  · exact orb45
  · exact orb46
  · exact orb47
  · exact orb48
  · exact orb49
  · exact orb50
  · exact orb51
  · exact orb52
  · exact orb53
  · exact orb54
  · exact orb55
  · exact orb56
  · exact orb57
  · exact orb58
  · exact orb59
  · exact orb60
  · exact orb61
  · exact orb62
  · exact orb63
  · exact orb64
  · exact orb65
  · exact orb66
  · exact orb67
  · exact orb68
  · exact orb69
  · exact orb70
  · exact orb71
  · exact orb72
  · exact orb73
  · exact orb74
  · exact orb75
  · exact orb76
  · exact orb77
  · exact orb78
  · exact orb79
  · exact orb80
  · exact orb81
  · exact orb82
  · exact orb83
  · exact orb84
  · exact orb85
  · exact orb86
  · exact orb87
  · exact orb88
  · exact orb89
  · exact orb90
  · exact orb91
  · exact orb92
  · exact orb93
  · exact orb94
  · exact orb95
  · exact orb96
  · exact orb97
  · exact orb98
  · exact orb99
  · exact orb100
  · exact orb101
  · exact orb102
  · exact orb103
  · exact orb104
  · exact orb105
  · exact orb106

theorem clsCheck_P : clsCheck 11 ktP cctP wtP = true := by
  refine clsCheck_of_prefixes 4 (by decide) (all_of_flatten _ tblocks _ (by decide +kernel) ?_)
  intro b hb
  simp only [tblocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact cls14
  · exact cls15
  · exact cls16
  · exact cls17
  · exact cls18
  · exact cls19
  · exact cls20
  · exact cls21
  · exact cls22
  · exact cls23
  · exact cls24
  · exact cls25
  · exact cls26
  · exact cls27
  · exact cls28
  · exact cls29
  · exact cls30
  · exact cls31
  · exact cls32
  · exact cls33
  · exact cls34
  · exact cls35
  · exact cls36
  · exact cls37
  · exact cls38
  · exact cls39
  · exact cls40

theorem countReducible_cfP : CountReducible (cfmap cfP).map (cfring cfP) (cfcontract cfP) :=
  count_check_sound cctP_eq hco wtP orbCheck_P clsCheck_P

/-- **This piece does not embed in a minimal counterexample.** -/
theorem not_embed {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cfP).Dart → Dm}
    (hemb : (cfmap cfP).map.Embeddable (cfring cfP)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cfP).map Gm h {z | (cfmap cfP).map.Kernel (cfring cfP) z}) :
    False :=
  not_embed_count_reducible hemb hmin hpre countReducible_cfP

end Piece553
end Count
end FourColor

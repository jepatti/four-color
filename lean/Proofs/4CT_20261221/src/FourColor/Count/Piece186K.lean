import FourColor.Count.Piece186V0
import FourColor.Count.Piece186V1
import FourColor.Count.Piece186V2
import FourColor.Count.Piece186V3
import FourColor.Count.Piece186V4
import FourColor.Count.Piece186V5
import FourColor.Count.Piece186V6
import FourColor.Count.Piece186V7
import FourColor.Count.Piece186V8
import FourColor.Count.Piece186V9
import FourColor.Count.Piece186V10
import FourColor.Count.Piece186V11
import FourColor.Count.Piece186V12
import FourColor.Count.Piece186V13
import FourColor.Count.Piece186V14
import FourColor.Count.Piece186V15
import FourColor.Count.Piece186V16
import FourColor.Count.Piece186V17
import FourColor.Count.Piece186V18
import FourColor.Count.Piece186V19
import FourColor.Count.Piece186V20
import FourColor.Count.Piece186V21
import FourColor.Count.Piece186V22
import FourColor.Count.Piece186V23
import FourColor.Count.Piece186V24
import FourColor.Count.Piece186V25
import FourColor.Count.Piece186V26
import FourColor.Count.Piece186V27
import FourColor.Count.Piece186V28
import FourColor.Count.Piece186V29
import FourColor.Count.Piece186V30
import FourColor.Count.Piece186V31
import FourColor.Count.Piece186V32
import FourColor.Count.Piece186V33
import FourColor.Count.Piece186V34
import FourColor.Count.Piece186V35
import FourColor.Count.Piece186V36
import FourColor.Count.Piece186V37
import FourColor.Count.Piece186V38
import FourColor.Count.Piece186V39
import FourColor.Count.Piece186V40
import FourColor.Count.Piece186V41
import FourColor.Count.Piece186V42
import FourColor.Count.Piece186V43
import FourColor.Count.Piece186V44
import FourColor.Count.Piece186V45
import FourColor.Count.Piece186V46
import FourColor.Count.Piece186V47
import FourColor.Count.Piece186V48
import FourColor.Count.Piece186V49
import FourColor.Count.Piece186V50
import FourColor.Count.Piece186V51
import FourColor.Count.Piece186V52
import FourColor.Count.Piece186V53
import FourColor.Count.Piece186V54
import FourColor.Count.Piece186V55
import FourColor.Count.Piece186V56
import FourColor.Count.Piece186V57
import FourColor.Count.Piece186V58
import FourColor.Count.Piece186V59
import FourColor.Count.Piece186V60
import FourColor.Count.Piece186V61
import FourColor.Count.Piece186V62
import FourColor.Count.Piece186V63
import FourColor.Count.Piece186V64
import FourColor.Count.Piece186V65
import FourColor.Count.Piece186V66
import FourColor.Count.Piece186V67
import FourColor.Count.Piece186V68
import FourColor.Count.Piece186V69
import FourColor.Count.Piece186V70
import FourColor.Count.Piece186V71
import FourColor.Count.Piece186V72
import FourColor.Count.Piece186V73
import FourColor.Count.Piece186V74
import FourColor.Count.Piece186V75
import FourColor.Count.Piece186V76
import FourColor.Count.Piece186V77
import FourColor.Count.Piece186V78
import FourColor.Count.Piece186V79
import FourColor.Count.Piece186V80
import FourColor.Count.Piece186KC

namespace FourColor
namespace Count
namespace Piece186

-- membership by a chain of `memAll` (an rcases over hundreds of cases stalls the elaborator)
theorem memAll {α : Type} {p : α → Prop} (a : α) (l : List α) (ha : p a) (hl : ∀ x ∈ l, p x) :
    ∀ x ∈ a :: l, p x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact ha
  · exact hl x h

set_option maxRecDepth 100000 in
theorem hcov : (allT bm).all (covPred bm ktP bKM) = true := by
  refine allT_of_prefixes 5 (by decide) _ (all_of_flatten _ tblocks _ (by decide +kernel) ?_)
  unfold tblocks
  exact (memAll _ _ cov0 (memAll _ _ cov1 (memAll _ _ cov2 (memAll _ _ cov3 (memAll _ _ cov4 (memAll _ _ cov5 (memAll _ _ cov6 (memAll _ _ cov7 (memAll _ _ cov8 (memAll _ _ cov9 (memAll _ _ cov10 (memAll _ _ cov11 (memAll _ _ cov12 (memAll _ _ cov13 (memAll _ _ cov14 (memAll _ _ cov15 (memAll _ _ cov16 (memAll _ _ cov17 (memAll _ _ cov18 (memAll _ _ cov19 (memAll _ _ cov20 (memAll _ _ cov21 (memAll _ _ cov22 (memAll _ _ cov23 (memAll _ _ cov24 (memAll _ _ cov25 (memAll _ _ cov26 (memAll _ _ cov27 (memAll _ _ cov28 (memAll _ _ cov29 (memAll _ _ cov30 (memAll _ _ cov31 (memAll _ _ cov32 (memAll _ _ cov33 (memAll _ _ cov34 (memAll _ _ cov35 (memAll _ _ cov36 (memAll _ _ cov37 (memAll _ _ cov38 (memAll _ _ cov39 (memAll _ _ cov40 (memAll _ _ cov41 (memAll _ _ cov42 (memAll _ _ cov43 (memAll _ _ cov44 (memAll _ _ cov45 (memAll _ _ cov46 (memAll _ _ cov47 (memAll _ _ cov48 (memAll _ _ cov49 (memAll _ _ cov50 (memAll _ _ cov51 (memAll _ _ cov52 (memAll _ _ cov53 (memAll _ _ cov54 (memAll _ _ cov55 (memAll _ _ cov56 (memAll _ _ cov57 (memAll _ _ cov58 (memAll _ _ cov59 (memAll _ _ cov60 (memAll _ _ cov61 (memAll _ _ cov62 (memAll _ _ cov63 (memAll _ _ cov64 (memAll _ _ cov65 (memAll _ _ cov66 (memAll _ _ cov67 (memAll _ _ cov68 (memAll _ _ cov69 (memAll _ _ cov70 (memAll _ _ cov71 (memAll _ _ cov72 (memAll _ _ cov73 (memAll _ _ cov74 (memAll _ _ cov75 (memAll _ _ cov76 (memAll _ _ cov77 (memAll _ _ cov78 (memAll _ _ cov79 (memAll _ _ cov80 (memAll _ _ cov81 (memAll _ _ cov82 (memAll _ _ cov83 (memAll _ _ cov84 (memAll _ _ cov85 (memAll _ _ cov86 (memAll _ _ cov87 (memAll _ _ cov88 (memAll _ _ cov89 (memAll _ _ cov90 (memAll _ _ cov91 (memAll _ _ cov92 (memAll _ _ cov93 (memAll _ _ cov94 (memAll _ _ cov95 (memAll _ _ cov96 (memAll _ _ cov97 (memAll _ _ cov98 (memAll _ _ cov99 (memAll _ _ cov100 (memAll _ _ cov101 (memAll _ _ cov102 (memAll _ _ cov103 (memAll _ _ cov104 (memAll _ _ cov105 (memAll _ _ cov106 (memAll _ _ cov107 (memAll _ _ cov108 (memAll _ _ cov109 (memAll _ _ cov110 (memAll _ _ cov111 (memAll _ _ cov112 (memAll _ _ cov113 (memAll _ _ cov114 (memAll _ _ cov115 (memAll _ _ cov116 (memAll _ _ cov117 (memAll _ _ cov118 (memAll _ _ cov119 (memAll _ _ cov120 (memAll _ _ cov121 (memAll _ _ cov122 (memAll _ _ cov123 (memAll _ _ cov124 (memAll _ _ cov125 (memAll _ _ cov126 (memAll _ _ cov127 (memAll _ _ cov128 (memAll _ _ cov129 (memAll _ _ cov130 (memAll _ _ cov131 (memAll _ _ cov132 (memAll _ _ cov133 (memAll _ _ cov134 (memAll _ _ cov135 (memAll _ _ cov136 (memAll _ _ cov137 (memAll _ _ cov138 (memAll _ _ cov139 (memAll _ _ cov140 (memAll _ _ cov141 (memAll _ _ cov142 (memAll _ _ cov143 (memAll _ _ cov144 (memAll _ _ cov145 (memAll _ _ cov146 (memAll _ _ cov147 (memAll _ _ cov148 (memAll _ _ cov149 (memAll _ _ cov150 (memAll _ _ cov151 (memAll _ _ cov152 (memAll _ _ cov153 (memAll _ _ cov154 (memAll _ _ cov155 (memAll _ _ cov156 (memAll _ _ cov157 (memAll _ _ cov158 (memAll _ _ cov159 (memAll _ _ cov160 (memAll _ _ cov161 (memAll _ _ cov162 (memAll _ _ cov163 (memAll _ _ cov164 (memAll _ _ cov165 (memAll _ _ cov166 (memAll _ _ cov167 (memAll _ _ cov168 (memAll _ _ cov169 (memAll _ _ cov170 (memAll _ _ cov171 (memAll _ _ cov172 (memAll _ _ cov173 (memAll _ _ cov174 (memAll _ _ cov175 (memAll _ _ cov176 (memAll _ _ cov177 (memAll _ _ cov178 (memAll _ _ cov179 (memAll _ _ cov180 (memAll _ _ cov181 (memAll _ _ cov182 (memAll _ _ cov183 (memAll _ _ cov184 (memAll _ _ cov185 (memAll _ _ cov186 (memAll _ _ cov187 (memAll _ _ cov188 (memAll _ _ cov189 (memAll _ _ cov190 (memAll _ _ cov191 (memAll _ _ cov192 (memAll _ _ cov193 (memAll _ _ cov194 (memAll _ _ cov195 (memAll _ _ cov196 (memAll _ _ cov197 (memAll _ _ cov198 (memAll _ _ cov199 (memAll _ _ cov200 (memAll _ _ cov201 (memAll _ _ cov202 (memAll _ _ cov203 (memAll _ _ cov204 (memAll _ _ cov205 (memAll _ _ cov206 (memAll _ _ cov207 (memAll _ _ cov208 (memAll _ _ cov209 (memAll _ _ cov210 (memAll _ _ cov211 (memAll _ _ cov212 (memAll _ _ cov213 (memAll _ _ cov214 (memAll _ _ cov215 (memAll _ _ cov216 (memAll _ _ cov217 (memAll _ _ cov218 (memAll _ _ cov219 (memAll _ _ cov220 (memAll _ _ cov221 (memAll _ _ cov222 (memAll _ _ cov223 (memAll _ _ cov224 (memAll _ _ cov225 (memAll _ _ cov226 (memAll _ _ cov227 (memAll _ _ cov228 (memAll _ _ cov229 (memAll _ _ cov230 (memAll _ _ cov231 (memAll _ _ cov232 (memAll _ _ cov233 (memAll _ _ cov234 (memAll _ _ cov235 (memAll _ _ cov236 (memAll _ _ cov237 (memAll _ _ cov238 (memAll _ _ cov239 (memAll _ _ cov240 (memAll _ _ cov241 (memAll _ _ cov242 (fun _ h => absurd h List.not_mem_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem hco : ∀ e : List Color, e.length = cprsize cfP.prog - 1 → Ctree.mem ktP (evenize e) = false →
    KempeCoclosure ((cfmap cfP).map.RingTrace ((cfmap cfP).cpring.rotate 1)) (completeTrace e) :=
  coclosure_of_bulk bhcf bR bH bC (by rw [bhH, Bulk.length_minPerm]) (by decide) bhH bhgood bhchoice bhpairs
    bhkm hcov

end Piece186
end Count
end FourColor

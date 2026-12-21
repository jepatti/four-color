import FourColor.Count.Piece465V0
import FourColor.Count.Piece465V1
import FourColor.Count.Piece465V2
import FourColor.Count.Piece465V3
import FourColor.Count.Piece465V4
import FourColor.Count.Piece465V5
import FourColor.Count.Piece465V6
import FourColor.Count.Piece465V7
import FourColor.Count.Piece465V8
import FourColor.Count.Piece465V9
import FourColor.Count.Piece465V10
import FourColor.Count.Piece465V11
import FourColor.Count.Piece465V12
import FourColor.Count.Piece465V13
import FourColor.Count.Piece465V14
import FourColor.Count.Piece465V15
import FourColor.Count.Piece465V16
import FourColor.Count.Piece465V17
import FourColor.Count.Piece465V18
import FourColor.Count.Piece465V19
import FourColor.Count.Piece465V20
import FourColor.Count.Piece465V21
import FourColor.Count.Piece465V22
import FourColor.Count.Piece465V23
import FourColor.Count.Piece465V24
import FourColor.Count.Piece465V25
import FourColor.Count.Piece465V26
import FourColor.Count.Piece465V27
import FourColor.Count.Piece465V28
import FourColor.Count.Piece465V29
import FourColor.Count.Piece465V30
import FourColor.Count.Piece465V31
import FourColor.Count.Piece465V32
import FourColor.Count.Piece465V33
import FourColor.Count.Piece465V34
import FourColor.Count.Piece465V35
import FourColor.Count.Piece465V36
import FourColor.Count.Piece465V37
import FourColor.Count.Piece465V38
import FourColor.Count.Piece465V39
import FourColor.Count.Piece465V40
import FourColor.Count.Piece465V41
import FourColor.Count.Piece465V42
import FourColor.Count.Piece465V43
import FourColor.Count.Piece465V44
import FourColor.Count.Piece465V45
import FourColor.Count.Piece465V46
import FourColor.Count.Piece465V47
import FourColor.Count.Piece465V48
import FourColor.Count.Piece465V49
import FourColor.Count.Piece465V50
import FourColor.Count.Piece465V51
import FourColor.Count.Piece465V52
import FourColor.Count.Piece465V53
import FourColor.Count.Piece465V54
import FourColor.Count.Piece465V55
import FourColor.Count.Piece465V56
import FourColor.Count.Piece465V57
import FourColor.Count.Piece465V58
import FourColor.Count.Piece465V59
import FourColor.Count.Piece465V60
import FourColor.Count.Piece465V61
import FourColor.Count.Piece465V62
import FourColor.Count.Piece465V63
import FourColor.Count.Piece465V64
import FourColor.Count.Piece465V65
import FourColor.Count.Piece465V66
import FourColor.Count.Piece465V67
import FourColor.Count.Piece465V68
import FourColor.Count.Piece465V69
import FourColor.Count.Piece465V70
import FourColor.Count.Piece465V71
import FourColor.Count.Piece465V72
import FourColor.Count.Piece465V73
import FourColor.Count.Piece465V74
import FourColor.Count.Piece465V75
import FourColor.Count.Piece465V76
import FourColor.Count.Piece465V77
import FourColor.Count.Piece465V78
import FourColor.Count.Piece465V79
import FourColor.Count.Piece465V80
import FourColor.Count.Piece465KC

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem hcov : (allT bm).all (covPred bm ktP bKM) = true := by
  refine allT_of_prefixes 5 (by decide) _ (all_of_flatten _ tblocks _ (by decide +kernel) ?_)
  intro b hb
  simp only [tblocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cov0
  · exact cov1
  · exact cov2
  · exact cov3
  · exact cov4
  · exact cov5
  · exact cov6
  · exact cov7
  · exact cov8
  · exact cov9
  · exact cov10
  · exact cov11
  · exact cov12
  · exact cov13
  · exact cov14
  · exact cov15
  · exact cov16
  · exact cov17
  · exact cov18
  · exact cov19
  · exact cov20
  · exact cov21
  · exact cov22
  · exact cov23
  · exact cov24
  · exact cov25
  · exact cov26
  · exact cov27
  · exact cov28
  · exact cov29
  · exact cov30
  · exact cov31
  · exact cov32
  · exact cov33
  · exact cov34
  · exact cov35
  · exact cov36
  · exact cov37
  · exact cov38
  · exact cov39
  · exact cov40
  · exact cov41
  · exact cov42
  · exact cov43
  · exact cov44
  · exact cov45
  · exact cov46
  · exact cov47
  · exact cov48
  · exact cov49
  · exact cov50
  · exact cov51
  · exact cov52
  · exact cov53
  · exact cov54
  · exact cov55
  · exact cov56
  · exact cov57
  · exact cov58
  · exact cov59
  · exact cov60
  · exact cov61
  · exact cov62
  · exact cov63
  · exact cov64
  · exact cov65
  · exact cov66
  · exact cov67
  · exact cov68
  · exact cov69
  · exact cov70
  · exact cov71
  · exact cov72
  · exact cov73
  · exact cov74
  · exact cov75
  · exact cov76
  · exact cov77
  · exact cov78
  · exact cov79
  · exact cov80
  · exact cov81
  · exact cov82
  · exact cov83
  · exact cov84
  · exact cov85
  · exact cov86
  · exact cov87
  · exact cov88
  · exact cov89
  · exact cov90
  · exact cov91
  · exact cov92
  · exact cov93
  · exact cov94
  · exact cov95
  · exact cov96
  · exact cov97
  · exact cov98
  · exact cov99
  · exact cov100
  · exact cov101
  · exact cov102
  · exact cov103
  · exact cov104
  · exact cov105
  · exact cov106
  · exact cov107
  · exact cov108
  · exact cov109
  · exact cov110
  · exact cov111
  · exact cov112
  · exact cov113
  · exact cov114
  · exact cov115
  · exact cov116
  · exact cov117
  · exact cov118
  · exact cov119
  · exact cov120
  · exact cov121
  · exact cov122
  · exact cov123
  · exact cov124
  · exact cov125
  · exact cov126
  · exact cov127
  · exact cov128
  · exact cov129
  · exact cov130
  · exact cov131
  · exact cov132
  · exact cov133
  · exact cov134
  · exact cov135
  · exact cov136
  · exact cov137
  · exact cov138
  · exact cov139
  · exact cov140
  · exact cov141
  · exact cov142
  · exact cov143
  · exact cov144
  · exact cov145
  · exact cov146
  · exact cov147
  · exact cov148
  · exact cov149
  · exact cov150
  · exact cov151
  · exact cov152
  · exact cov153
  · exact cov154
  · exact cov155
  · exact cov156
  · exact cov157
  · exact cov158
  · exact cov159
  · exact cov160
  · exact cov161
  · exact cov162
  · exact cov163
  · exact cov164
  · exact cov165
  · exact cov166
  · exact cov167
  · exact cov168
  · exact cov169
  · exact cov170
  · exact cov171
  · exact cov172
  · exact cov173
  · exact cov174
  · exact cov175
  · exact cov176
  · exact cov177
  · exact cov178
  · exact cov179
  · exact cov180
  · exact cov181
  · exact cov182
  · exact cov183
  · exact cov184
  · exact cov185
  · exact cov186
  · exact cov187
  · exact cov188
  · exact cov189
  · exact cov190
  · exact cov191
  · exact cov192
  · exact cov193
  · exact cov194
  · exact cov195
  · exact cov196
  · exact cov197
  · exact cov198
  · exact cov199
  · exact cov200
  · exact cov201
  · exact cov202
  · exact cov203
  · exact cov204
  · exact cov205
  · exact cov206
  · exact cov207
  · exact cov208
  · exact cov209
  · exact cov210
  · exact cov211
  · exact cov212
  · exact cov213
  · exact cov214
  · exact cov215
  · exact cov216
  · exact cov217
  · exact cov218
  · exact cov219
  · exact cov220
  · exact cov221
  · exact cov222
  · exact cov223
  · exact cov224
  · exact cov225
  · exact cov226
  · exact cov227
  · exact cov228
  · exact cov229
  · exact cov230
  · exact cov231
  · exact cov232
  · exact cov233
  · exact cov234
  · exact cov235
  · exact cov236
  · exact cov237
  · exact cov238
  · exact cov239
  · exact cov240
  · exact cov241
  · exact cov242

theorem hco : ∀ e : List Color, e.length = cprsize cfP.prog - 1 → Ctree.mem ktP (evenize e) = false →
    KempeCoclosure ((cfmap cfP).map.RingTrace ((cfmap cfP).cpring.rotate 1)) (completeTrace e) :=
  coclosure_of_bulk bhcf bR bH bC (by rw [bhH, Bulk.length_minPerm]) (by decide) bhH bhgood bhchoice bhpairs
    bhkm hcov

end Piece465
end Count
end FourColor

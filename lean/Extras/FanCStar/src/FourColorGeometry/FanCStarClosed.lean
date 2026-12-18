import FourColorGeometry.FanCStarCkA
import FourColorGeometry.FanCStarCkB
import FourColorGeometry.FanCStarCore

/-! The generated item list is closed and every root loop has a fixed point. -/

namespace FourColor
namespace FanCStar

theorem certS_length : certS.length = 273 := by decide +kernel

theorem certS_range : chkRange certS 0 273 = true := by
  have h0 : chkRange certS 0 0 = true := by simp [chkRange]
  have h1 := chkRange_all certS 0 10 h0 ck_0
  have h2 := chkRange_all certS 10 10 h1 ck_10
  have h3 := chkRange_all certS 20 10 h2 ck_20
  have h4 := chkRange_all certS 30 10 h3 ck_30
  have h5 := chkRange_all certS 40 10 h4 ck_40
  have h6 := chkRange_all certS 50 10 h5 ck_50
  have h7 := chkRange_all certS 60 10 h6 ck_60
  have h8 := chkRange_all certS 70 10 h7 ck_70
  have h9 := chkRange_all certS 80 10 h8 ck_80
  have h10 := chkRange_all certS 90 10 h9 ck_90
  have h11 := chkRange_all certS 100 10 h10 ck_100
  have h12 := chkRange_all certS 110 10 h11 ck_110
  have h13 := chkRange_all certS 120 10 h12 ck_120
  have h14 := chkRange_all certS 130 10 h13 ck_130
  have h15 := chkRange_all certS 140 10 h14 ck_140
  have h16 := chkRange_all certS 150 10 h15 ck_150
  have h17 := chkRange_all certS 160 10 h16 ck_160
  have h18 := chkRange_all certS 170 10 h17 ck_170
  have h19 := chkRange_all certS 180 10 h18 ck_180
  have h20 := chkRange_all certS 190 10 h19 ck_190
  have h21 := chkRange_all certS 200 10 h20 ck_200
  have h22 := chkRange_all certS 210 10 h21 ck_210
  have h23 := chkRange_all certS 220 10 h22 ck_220
  have h24 := chkRange_all certS 230 10 h23 ck_230
  have h25 := chkRange_all certS 240 10 h24 ck_240
  have h26 := chkRange_all certS 250 10 h25 ck_250
  have h27 := chkRange_all certS 260 10 h26 ck_260
  have h28 := chkRange_all certS 270 3 h27 ck_270
  exact h28

theorem certS_closed : Closed certS := closed_of_range certS (by rw [certS_length]; exact certS_range)

theorem certS_roots : rootsB certS = true := by decide +kernel

end FanCStar
end FourColor

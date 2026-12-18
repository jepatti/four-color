import FourColor.Genred.Fan.FanProg
import FourColor.Genred.Fan.RingArity

/-! # Embeddability of the fan configurations past hub 11 -/

namespace FourColor

/-- Any configuration whose program is the fan program is embeddable once the two
computed checks pass. -/
theorem embeddable_fan_cf {cf : Config} {n : ℕ} (hn : 6 ≤ n) (hp : cf.prog = fanProg n)
    (har : ∀ a ∈ ringAr (fanProg n), 3 ≤ a ∧ a ≤ 6)
    (hr2 : cpradius2 (fanProg n) (cpksize (fanProg n)) = true) :
    (cfmap cf).map.Embeddable (cfring cf) := by
  have := embeddable_of_ringAr (fanProg_isConfig n hn) har hr2
  obtain ⟨s, c, p⟩ := cf
  dsimp only at hp
  subst hp
  exact this

theorem fan_ringAr_12 : ∀ a ∈ ringAr (fanProg 12), 3 ≤ a ∧ a ≤ 6 := by decide
theorem fan_radius2_12 : cpradius2 (fanProg 12) (cpksize (fanProg 12)) = true := by decide

theorem fan_ringAr_13 : ∀ a ∈ ringAr (fanProg 13), 3 ≤ a ∧ a ≤ 6 := by decide
theorem fan_radius2_13 : cpradius2 (fanProg 13) (cpksize (fanProg 13)) = true := by decide
theorem fan_ringAr_14 : ∀ a ∈ ringAr (fanProg 14), 3 ≤ a ∧ a ≤ 6 := by decide
theorem fan_radius2_14 : cpradius2 (fanProg 14) (cpksize (fanProg 14)) = true := by decide
theorem fan_ringAr_15 : ∀ a ∈ ringAr (fanProg 15), 3 ≤ a ∧ a ≤ 6 := by decide
theorem fan_radius2_15 : cpradius2 (fanProg 15) (cpksize (fanProg 15)) = true := by decide
theorem fan_ringAr_16 : ∀ a ∈ ringAr (fanProg 16), 3 ≤ a ∧ a ≤ 6 := by decide
theorem fan_radius2_16 : cpradius2 (fanProg 16) (cpksize (fanProg 16)) = true := by decide
theorem fan_ringAr_17 : ∀ a ∈ ringAr (fanProg 17), 3 ≤ a ∧ a ≤ 6 := by decide
theorem fan_radius2_17 : cpradius2 (fanProg 17) (cpksize (fanProg 17)) = true := by decide

/-- The fan configurations for hubs 12 to 17 are embeddable. -/
theorem embeddable_fan_12 {cf : Config} (hp : cf.prog = fanProg 12) :
    (cfmap cf).map.Embeddable (cfring cf) :=
  embeddable_fan_cf (by norm_num) hp fan_ringAr_12 fan_radius2_12
theorem embeddable_fan_13 {cf : Config} (hp : cf.prog = fanProg 13) :
    (cfmap cf).map.Embeddable (cfring cf) :=
  embeddable_fan_cf (by norm_num) hp fan_ringAr_13 fan_radius2_13
theorem embeddable_fan_14 {cf : Config} (hp : cf.prog = fanProg 14) :
    (cfmap cf).map.Embeddable (cfring cf) :=
  embeddable_fan_cf (by norm_num) hp fan_ringAr_14 fan_radius2_14
theorem embeddable_fan_15 {cf : Config} (hp : cf.prog = fanProg 15) :
    (cfmap cf).map.Embeddable (cfring cf) :=
  embeddable_fan_cf (by norm_num) hp fan_ringAr_15 fan_radius2_15
theorem embeddable_fan_16 {cf : Config} (hp : cf.prog = fanProg 16) :
    (cfmap cf).map.Embeddable (cfring cf) :=
  embeddable_fan_cf (by norm_num) hp fan_ringAr_16 fan_radius2_16
theorem embeddable_fan_17 {cf : Config} (hp : cf.prog = fanProg 17) :
    (cfmap cf).map.Embeddable (cfring cf) :=
  embeddable_fan_cf (by norm_num) hp fan_ringAr_17 fan_radius2_17

/-- Negative control: the one-step program `[Y]` has ring arities `[2, 2, 2]`, so the
tracker refuses it. -/
example : ringAr [.Y] = [2, 2, 2] := by decide
example : ¬ ∀ a ∈ ringAr [.Y], 3 ≤ a ∧ a ≤ 6 := by decide

end FourColor

#print axioms FourColor.embeddable_fan_17

module

public import FanCStar.Core
public import FanCStar.CheckA
public import FanCStar.CheckB
public meta import FanCStar.Gen

@[expose] public section

/-! The list of items is closed, and every root loop has a fixed point. -/

namespace FanCStar

join_items 28

theorem certS_length : certS.length ≤ 280 := by decide +kernel

theorem certS_closed : Saturated certS := by
  refine saturated_of_range certS ?_
  have h := items
  rw [chkRange, List.drop_zero, List.take_of_length_le certS_length] at h
  rwa [chkRange, List.drop_zero, List.take_length]

theorem certS_roots : rootsB certS = true := by decide +kernel

end FanCStar

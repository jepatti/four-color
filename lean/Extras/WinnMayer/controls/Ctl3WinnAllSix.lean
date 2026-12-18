import WinnMayer.Winn.Present6

/-! Control (must fail): the unrestricted hub-6 part is not the all-6 wheel. -/

open FourColor FourColor.WinnMayer.Mayer FourColor.WinnMayer.Winn

example : SucceedsInW (Part.free 6) (Part.free 6) := succeedW_by_allSix (by decide +kernel)

import WinnMayer.Mayer.Present7

/-! Control (must fail): the hub-7 case of Mayer's case does not close at the root, before any split. -/

open FourColor FourColor.WinnMayer.Mayer

example : SucceedsInM (Part.free 7) (Part.free 7) := succeedM_by_reducibility (by decide +kernel)

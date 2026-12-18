import WinnMayer.Present5

/-! Control (must fail): the hub-5 case of the seven-neighbor theorem does not close at the root, before any split. -/

open FourColor FourColor.WinnMayer

example : SucceedsInC 6 (Part.free 5) (Part.free 5) := succeedC_by_reducibility (by decide +kernel)

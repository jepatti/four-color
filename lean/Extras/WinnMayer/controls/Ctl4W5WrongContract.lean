import WinnMayer.Lift.ReducibleW5

/-! Control (must fail): W5 with a different four-edge contract has a long lift. -/

open FourColor

example : liftCheck ⟨false, [5, 7, 15, 19], cfW5.prog⟩ = true := by decide +kernel

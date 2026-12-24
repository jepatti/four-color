import FCT.Riordan.Twelve
/-! Must fail: the function `bad` breaks the ring equation at ring 12. -/
open FCT.Riordan
example : rotZ (1, 0) bad [(0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (0, 1), (1, 1)] = 0 := by decide +kernel

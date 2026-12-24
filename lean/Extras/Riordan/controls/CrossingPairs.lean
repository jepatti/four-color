import FCT.Riordan.Controls
/-! Must fail: two crossing pairs of equal edges do not satisfy the ring equation. -/
open FCT.Riordan
example : rot (1, 0) crossing [(0, 1), (0, 1), (1, 1), (0, 1)] = 0 := by decide +kernel

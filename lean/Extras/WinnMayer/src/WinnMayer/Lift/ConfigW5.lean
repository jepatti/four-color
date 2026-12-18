import FourColor.CfMap

/-! Configuration W5: a 5 surrounded by five 6s (ring 10; Chojnacki's and Winn's reduction).
Contract: one rim vertex to its middle ring neighbor plus the three rim edges away from it
(no triad, so handled by `NoLongLift` instead of `ValidContract`). -/

namespace FourColor

def cfW5 : Config :=
  ⟨false, [0, 15, 19, 22], [.H, .R 1, .H, .R 8, .H, .R 1, .H, .R 2, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y,
    .R 2, .Y, .Y, .R 1, .Y, .Y, .Y]⟩

end FourColor

import FourColor.CfMap

/-!
# The fan configuration F15

A face of arity 9 with 7 consecutive pentagon neighbours (the n - 2 fan, n = 15), with the
sparse contract cc* of the odd n - 2 fan lemma: v1-h2, v1-r1 and h-vj, vj-rj for odd j >= 3.
-/

namespace FourColor

/-- The configuration F15. -/
def cfF15 : Config :=
  ⟨false, [1, 2, 6, 9, 16, 22, 28, 34, 40, 45, 47, 49, 51, 53], [.H, .R 1, .H, .R 2, .H, .R 15, .Y, .R 13, .H, .R 1, .Y, .R 13, .H, .R 13, .H, .R 13, .H, .R 13, .H, .R 13, .H, .R 13, .H, .R 13, .H, .R 13, .H, .R 13, .H, .R 13, .H, .R 13, .Y, .R 11, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y]⟩

end FourColor

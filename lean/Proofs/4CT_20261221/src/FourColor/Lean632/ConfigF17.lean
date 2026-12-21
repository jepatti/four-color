import FourColor.CfMap

/-!
# The fan configuration F17

A face of arity 9 with 7 consecutive pentagon neighbours (the n - 2 fan, n = 17), with the
sparse contract cc* of the odd n - 2 fan lemma: v1-h2, v1-r1 and h-vj, vj-rj for odd j >= 3.
-/

namespace FourColor

/-- The configuration F17. -/
def cfF17 : Config :=
  ⟨false, [1, 2, 6, 9, 16, 22, 28, 34, 40, 46, 51, 53, 55, 57, 59, 61], [.H, .R 1, .H, .R 2, .H, .R 17, .Y, .R 15, .H, .R 1, .Y, .R 15, .H, .R 15, .H, .R 15, .H, .R 15, .H, .R 15, .H, .R 15, .H, .R 15, .H, .R 15, .H, .R 15, .H, .R 15, .H, .R 15, .H, .R 15, .H, .R 15, .Y, .R 13, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y]⟩

end FourColor

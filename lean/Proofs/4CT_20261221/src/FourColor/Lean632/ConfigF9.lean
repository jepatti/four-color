import FourColor.CfMap

/-!
# The fan configuration F9

A face of arity 9 with 7 consecutive pentagon neighbours (the n - 2 fan, n = 9), with the
sparse contract cc* of the odd n - 2 fan lemma: v1-h2, v1-r1 and h-vj, vj-rj for odd j >= 3.
-/

namespace FourColor

/-- The configuration F9. -/
def cfF9 : Config :=
  ⟨false, [1, 2, 6, 9, 16, 22, 27, 29], [.H, .R 1, .H, .R 2, .H, .R 9, .Y, .R 7, .H, .R 1, .Y, .R 7, .H, .R 7, .H, .R 7, .H, .R 7, .H, .R 7, .Y, .R 5, .Y, .Y, .Y, .Y, .Y]⟩

end FourColor

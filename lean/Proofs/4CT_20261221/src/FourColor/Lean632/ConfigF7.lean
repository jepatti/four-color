import FourColor.CfMap

/-!
# The fan configuration F7

A face of arity 7 with 5 consecutive pentagon neighbours (the n - 2 fan, n = 7), with the
sparse contract cc* of the odd n - 2 fan lemma: v1-h2, v1-r1 and h-vj, vj-rj for odd j >= 3.
-/

namespace FourColor

/-- The configuration F7. -/
def cfF7 : Config :=
  ⟨false, [1, 2, 6, 9, 16, 21], [.H, .R 1, .H, .R 2, .H, .R 7, .Y, .R 5, .H, .R 1, .Y, .R 5, .H, .R 5, .H, .R 5, .Y, .R 3, .Y, .Y, .Y]⟩

end FourColor

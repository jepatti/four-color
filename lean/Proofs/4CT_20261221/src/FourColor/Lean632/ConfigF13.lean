import FourColor.CfMap

/-!
# The fan configuration F13

A face of arity 9 with 7 consecutive pentagon neighbours (the n - 2 fan, n = 13), with the
sparse contract cc* of the odd n - 2 fan lemma: v1-h2, v1-r1 and h-vj, vj-rj for odd j >= 3.
-/

namespace FourColor

/-- The configuration F13. -/
def cfF13 : Config :=
  ⟨false, [1, 2, 6, 9, 16, 22, 28, 34, 39, 41, 43, 45], [.H, .R 1, .H, .R 2, .H, .R 13, .Y, .R 11, .H, .R 1, .Y, .R 11, .H, .R 11, .H, .R 11, .H, .R 11, .H, .R 11, .H, .R 11, .H, .R 11, .H, .R 11, .H, .R 11, .Y, .R 9, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y]⟩

end FourColor

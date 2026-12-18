import FourColor.CfMap

/-!
# The fan configuration E8

A face of arity 8 with 6 consecutive pentagon neighbours (the n - 2 fan, n = 8, even), with the
sparse contract F1 of the even case: h-vj, vj-r(j-1) for odd j < m, and v_m-h1, v_m-r(m-1).
-/

namespace FourColor

/-- The configuration E8. -/
def cfE8 : Config :=
  ⟨false, [0, 5, 7, 8, 14, 20, 24, 26], [.H, .R 1, .H, .R 2, .H, .R 8, .Y, .R 6, .H, .R 1, .Y, .R 6, .H, .R 6, .H, .R 6, .H, .R 6, .Y, .R 4, .Y, .Y, .Y, .Y]⟩

end FourColor

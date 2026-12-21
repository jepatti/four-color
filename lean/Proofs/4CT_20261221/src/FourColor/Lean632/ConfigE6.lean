import FourColor.CfMap

/-!
# The fan configuration E6

A face of arity 6 with 4 consecutive pentagon neighbours (the n - 2 fan, n = 6, even), with the
sparse contract F1 of the even case: h-vj, vj-r(j-1) for odd j < m, and v_m-h1, v_m-r(m-1).
-/

namespace FourColor

/-- The configuration E6. -/
def cfE6 : Config :=
  ⟨false, [0, 5, 7, 8, 14, 18], [.H, .R 1, .H, .R 2, .H, .R 6, .Y, .R 4, .H, .R 1, .Y, .R 4, .H, .R 4, .Y, .R 2, .Y, .Y]⟩

end FourColor

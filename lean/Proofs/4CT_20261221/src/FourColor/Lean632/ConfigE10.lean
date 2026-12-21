import FourColor.CfMap

/-!
# The fan configuration E10

A face of arity 10 with 8 consecutive pentagon neighbours (the n - 2 fan, n = 10, even), with the
sparse contract F1 of the even case: h-vj, vj-r(j-1) for odd j < m, and v_m-h1, v_m-r(m-1).
-/

namespace FourColor

/-- The configuration E10. -/
def cfE10 : Config :=
  ⟨false, [0, 5, 7, 8, 14, 20, 26, 30, 32, 34], [.H, .R 1, .H, .R 2, .H, .R 10, .Y, .R 8, .H, .R 1, .Y, .R 8, .H, .R 8, .H, .R 8, .H, .R 8, .H, .R 8, .H, .R 8, .Y, .R 6, .Y, .Y, .Y, .Y, .Y, .Y]⟩

end FourColor

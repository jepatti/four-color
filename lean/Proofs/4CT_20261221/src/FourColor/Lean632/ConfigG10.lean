import FourColor.CfMap

/-!
# The fan configuration G10

A face of arity 10 with 8 consecutive pentagon neighbours (the n - 2 fan, n = 10, even), with the
sparse contract G1 of the even case: h-vj, vj-r(j-1) for odd j <= m-3, h-vm, vm-rm, and
v(m-2)-r(m-3), v(m-2)-v(m-1), v(m-1)-r(m-1).
-/

namespace FourColor

/-- The configuration G10. -/
def cfG10 : Config :=
  ⟨false, [0, 5, 6, 9, 14, 20, 23, 27, 28, 30, 32], [.H, .R 1, .H, .R 2, .H, .R 10, .Y, .R 8, .H, .R 1, .Y, .R 8, .H, .R 8, .H, .R 8, .H, .R 8, .H, .R 8, .H, .R 8, .Y, .R 6, .Y, .Y, .Y, .Y, .Y, .Y]⟩

end FourColor

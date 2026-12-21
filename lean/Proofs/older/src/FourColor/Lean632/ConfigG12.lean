import FourColor.CfMap

/-!
# The fan configuration G12

A face of arity 12 with 10 consecutive pentagon neighbours (the n - 2 fan, n = 12, even), with the
sparse contract G1 of the even case: h-vj, vj-r(j-1) for odd j <= m-3, h-vm, vm-rm, and
v(m-2)-r(m-3), v(m-2)-v(m-1), v(m-1)-r(m-1).
-/

namespace FourColor

/-- The configuration G12. -/
def cfG12 : Config :=
  ⟨false, [0, 5, 6, 9, 14, 20, 26, 29, 33, 34, 36, 38, 40], [.H, .R 1, .H, .R 2, .H, .R 12, .Y, .R 10, .H, .R 1, .Y, .R 10, .H, .R 10, .H, .R 10, .H, .R 10, .H, .R 10, .H, .R 10, .H, .R 10, .H, .R 10, .Y, .R 8, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y]⟩

end FourColor

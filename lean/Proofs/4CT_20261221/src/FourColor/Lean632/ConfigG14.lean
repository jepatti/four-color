import FourColor.CfMap

/-!
# The fan configuration G14

A face of arity 14 with 12 consecutive pentagon neighbours (the n - 2 fan, n = 14, even), with the
sparse contract G1 of the even case: h-vj, vj-r(j-1) for odd j <= m-3, h-vm, vm-rm, and
v(m-2)-r(m-3), v(m-2)-v(m-1), v(m-1)-r(m-1).
-/

namespace FourColor

/-- The configuration G14. -/
def cfG14 : Config :=
  ⟨false, [0, 5, 6, 9, 14, 20, 26, 32, 35, 39, 40, 42, 44, 46, 48], [.H, .R 1, .H, .R 2, .H, .R 14, .Y, .R 12, .H, .R 1, .Y, .R 12, .H, .R 12, .H, .R 12, .H, .R 12, .H, .R 12, .H, .R 12, .H, .R 12, .H, .R 12, .H, .R 12, .H, .R 12, .Y, .R 10, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y, .Y]⟩

end FourColor

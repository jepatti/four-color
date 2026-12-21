import FourColor.CfMap

/-!
# The fan configuration G8

A face of arity 8 with 6 consecutive pentagon neighbours (the n - 2 fan, n = 8, even), with the
sparse contract G1 of the even case: h-vj, vj-r(j-1) for odd j <= m-3, h-vm, vm-rm, and
v(m-2)-r(m-3), v(m-2)-v(m-1), v(m-1)-r(m-1).
-/

namespace FourColor

/-- The configuration G8. -/
def cfG8 : Config :=
  ⟨false, [0, 5, 6, 9, 14, 17, 21, 22, 24], [.H, .R 1, .H, .R 2, .H, .R 8, .Y, .R 6, .H, .R 1, .Y, .R 6, .H, .R 6, .H, .R 6, .H, .R 6, .Y, .R 4, .Y, .Y, .Y, .Y]⟩

end FourColor

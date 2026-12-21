import FourColor.CfMap

/-!
# The fan configuration G6

A face of arity 6 with 4 consecutive pentagon neighbours (the n - 2 fan, n = 6, even), with the
sparse contract G1 of the even case: h-vj, vj-r(j-1) for odd j <= m-3, h-vm, vm-rm, and
v(m-2)-r(m-3), v(m-2)-v(m-1), v(m-1)-r(m-1).
-/

namespace FourColor

/-- The configuration G6. -/
def cfG6 : Config :=
  ⟨false, [0, 5, 6, 9, 10, 15, 16], [.H, .R 1, .H, .R 2, .H, .R 6, .Y, .R 4, .H, .R 1, .Y, .R 4, .H, .R 4, .Y, .R 2, .Y, .Y]⟩

end FourColor

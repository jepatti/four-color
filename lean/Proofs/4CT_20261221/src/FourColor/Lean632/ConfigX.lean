import FourColor.CfMap

/-!
# The new configuration X

Ring 13, kernel 8: a sub-configuration of the port's configurations 474 and
480 (indices 473 and 479).  Its construction program is configuration 474's
with that program's tenth step (an `H`) removed.  The contract is six kernel
edges (indices into `ctrenum`), beyond `ValidContract`'s cap of four; it is
handled by `Hypermap.NoLongLift` instead.
-/

namespace FourColor

/-- The configuration replacing 474 and 480. -/
def cfX : Config :=
  ⟨false, [4, 8, 17, 20, 27, 33], [.H, .R 2, .H, .R 12, .Y, .R 10, .H, .R 1, .Y, .R 9, .R 6,
    .H, .R 4, .H, .R 10, .H, .R 10, .H, .R 10, .Y, .R 9, .Y, .R 6, .H, .R 1, .Y, .R 7, .Y,
    .R 1, .Y, .R 3, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩

end FourColor

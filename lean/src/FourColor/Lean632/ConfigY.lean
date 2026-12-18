import FourColor.CfMap

/-!
# The new configuration Y

Ring 12, kernel 7: a sub-configuration of the port's configurations 423 and 432 (indices 422 and 431).
Its construction program is configuration 423's with that program's seventeenth step (an `H`) removed.  The contract is 5 kernel edges
(indices into `ctrenum`), beyond `ValidContract`'s cap of four.
-/

namespace FourColor

/-- The configuration Y. -/
def cfY : Config :=
  ⟨false, [0, 5, 11, 12, 23], [.H, .R 2, .H, .R 11, .Y, .R 4, .H, .R 9, .H, .R 1, .Y, .R 3, .H, .R 9, .Y, .R 3, .R 2, .H, .R 8, .Y, .R 3, .Y, .R 1, .Y, .R 3, .H, .R 1, .Y, .R 1, .Y, .R 3, .Y, .R 1, .Y]⟩

end FourColor

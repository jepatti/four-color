import FourColor.CfMap

/-!
# The new configuration W

Ring 13, kernel 8: a sub-configuration of the port's configurations 166, 169 and 217 (indices 165, 168 and 216).
Its construction program is configuration 166's with its third step (an `H`) removed.  The contract is 6 kernel edges
(indices into `ctrenum`), beyond `ValidContract`'s cap of four.
-/

namespace FourColor

/-- The configuration W. -/
def cfW : Config :=
  ⟨false, [8, 9, 15, 16, 29, 33], [.H, .R 10, .R 2, .H, .R 12, .Y, .R 8, .H, .R 10, .H, .R 1, .Y, .R 9, .H, .R 1, .Y, .R 1, .Y, .R 8, .H, .R 1, .Y, .R 1, .Y, .R 3, .H, .R 6, .H, .R 6, .Y, .R 5, .Y, .R 4, .Y, .Y, .Y]⟩

end FourColor

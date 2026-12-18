import FourColor.CfMap

/-!
# The new configuration Z

Ring 14, kernel 8: a sub-configuration of the port's configurations 221 and 231 (indices 220 and 230).
Its construction program is configuration 221's with its first step (an `H`) and the ring rotation after it removed.  The contract is 6 kernel edges
(indices into `ctrenum`), beyond `ValidContract`'s cap of four.
-/

namespace FourColor

/-- The configuration Z. -/
def cfZ : Config :=
  ⟨false, [8, 9, 15, 26, 32, 34], [.H, .R 12, .H, .R 1, .Y, .R 3, .H, .R 12, .Y, .R 4, .H, .R 10, .H, .R 1, .Y, .R 3, .H, .R 10, .Y, .R 3, .H, .R 9, .Y, .R 2, .H, .R 1, .Y, .R 1, .Y, .R 5, .Y, .R 3, .Y, .R 1, .Y, .R 2, .Y, .Y]⟩

end FourColor

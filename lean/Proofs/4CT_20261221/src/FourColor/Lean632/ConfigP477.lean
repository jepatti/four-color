import FourColor.CfMap

/-!
# The new configuration P477

A sub-configuration of the port's configuration 477 (index 476), one of the new pieces of the 616 and 558 lists.
Its construction program is configuration 477's with step 16 (counting from 0) removed.
The contract is 8 kernel edges (indices into `ctrenum`).
-/

namespace FourColor

/-- The configuration P477. -/
def cfP477 : Config :=
  ⟨false, [9, 10, 13, 14, 18, 21, 26, 29], [.H, .R 11, .H, .R 1, .Y, .R 9, .H, .R 2, .H, .R 11, .Y, .R 9, .H, .R 1, .Y, .R 8, .R 7, .H, .R 1, .H, .R 1, .Y, .R 7, .Y, .R 4, .H, .R 7, .Y, .Y, .R 1, .Y, .R 2, .Y, .R 2, .Y, .Y]⟩

end FourColor

import FourColor.CfMap

/-!
# The new configuration P475

A sub-configuration of the port's configuration 475 (index 474), one of the new pieces of the 616 and 558 lists.
Its construction program is configuration 475's with step 0 (counting from 0) removed.
The contract is 5 kernel edges (indices into `ctrenum`).
-/

namespace FourColor

/-- The configuration P475. -/
def cfP475 : Config :=
  ⟨false, [5, 16, 27, 30, 33], [.R 9, .H, .R 3, .H, .R 12, .H, .R 12, .Y, .R 10, .H, .R 1, .Y, .R 9, .H, .R 9, .H, .R 1, .Y, .R 8, .H, .R 1, .Y, .R 3, .H, .R 8, .Y, .R 3, .Y, .Y, .Y, .R 3, .Y, .R 1, .Y, .Y]⟩

end FourColor

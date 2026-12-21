import FourColor.CfMap

/-!
# The new configuration P386

A sub-configuration of the port's configuration 386 (index 385), one of the new pieces of the 616 and 558 lists.
Its construction program is configuration 386's with step 6 (counting from 0) removed.
The contract is 8 kernel edges (indices into `ctrenum`).
-/

namespace FourColor

/-- The configuration P386. -/
def cfP386 : Config :=
  ⟨false, [3, 6, 7, 18, 19, 22, 23, 29], [.H, .R 11, .H, .R 1, .Y, .R 8, .R 3, .H, .R 11, .H, .R 11, .Y, .R 8, .H, .R 2, .H, .R 10, .Y, .R 8, .H, .R 1, .Y, .R 8, .H, .R 8, .Y, .Y, .Y, .Y, .R 3, .Y, .R 2, .Y, .Y]⟩

end FourColor

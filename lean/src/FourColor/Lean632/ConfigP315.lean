import FourColor.CfMap

/-!
# The new configuration P315

A sub-configuration of the port's configuration 315 (index 314), one of the new pieces of the 616 and 558 lists.
Its construction program is configuration 315's with step 18 (counting from 0) removed.
The contract is 5 kernel edges (indices into `ctrenum`).
-/

namespace FourColor

/-- The configuration P315. -/
def cfP315 : Config :=
  ⟨false, [5, 17, 34, 38, 39], [.H, .R 12, .H, .R 1, .Y, .R 11, .H, .R 1, .Y, .R 10, .H, .R 1, .Y, .R 9, .H, .R 1, .Y, .R 8, .R 9, .H, .R 9, .H, .R 9, .H, .R 2, .H, .R 9, .Y, .R 3, .H, .R 8, .Y, .Y, .R 6, .Y, .R 4, .Y, .R 3, .Y, .R 2, .Y, .Y]⟩

end FourColor

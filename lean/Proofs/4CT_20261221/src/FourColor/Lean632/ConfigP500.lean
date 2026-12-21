import FourColor.CfMap

/-!
# The new configuration P500

A sub-configuration of the port's configuration 500 (index 499), one of the new pieces of the 616 and 558 lists.
Its construction program is configuration 500's with step 20 (counting from 0) removed.
The contract is 5 kernel edges (indices into `ctrenum`).
-/

namespace FourColor

/-- The configuration P500. -/
def cfP500 : Config :=
  ⟨false, [8, 9, 28, 31, 34], [.H, .R 12, .H, .R 1, .Y, .R 11, .H, .R 1, .Y, .R 9, .H, .R 2, .H, .R 11, .Y, .R 9, .H, .R 1, .Y, .R 8, .R 9, .H, .R 9, .Y, .R 3, .H, .R 8, .Y, .R 3, .Y, .Y, .Y, .R 4, .Y, .Y, .Y]⟩

end FourColor

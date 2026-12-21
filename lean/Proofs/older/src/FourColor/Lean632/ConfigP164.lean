import FourColor.CfMap

/-!
# The new configuration P164

A sub-configuration of the port's configuration 164 (index 163), one of the new pieces of the 616 and 558 lists.
Its construction program is configuration 164's with step 2 (counting from 0) removed.
The contract is 6 kernel edges (indices into `ctrenum`).
-/

namespace FourColor

/-- The configuration P164. -/
def cfP164 : Config :=
  ⟨false, [3, 6, 13, 21, 30, 32], [.H, .R 3, .R 11, .H, .R 1, .Y, .R 4, .H, .R 3, .H, .R 10, .H, .R 1, .Y, .R 3, .H, .R 10, .Y, .R 2, .H, .R 1, .Y, .R 3, .H, .R 8, .Y, .Y, .R 1, .Y, .R 1, .Y, .R 3, .Y, .Y, .Y]⟩

end FourColor

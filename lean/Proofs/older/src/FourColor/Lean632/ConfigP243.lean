import FourColor.CfMap

/-!
# The new configuration P243

A sub-configuration of the port's configuration 243 (index 242), one of the new pieces of the 616 and 558 lists.
Its construction program is configuration 243's with step 8 (counting from 0) removed.
The contract is 8 kernel edges (indices into `ctrenum`).
-/

namespace FourColor

/-- The configuration P243. -/
def cfP243 : Config :=
  ⟨false, [6, 11, 12, 15, 19, 21, 22, 27], [.H, .R 3, .H, .R 11, .H, .R 11, .Y, .R 7, .R 3, .H, .R 10, .H, .R 10, .Y, .R 7, .H, .R 2, .H, .R 9, .Y, .R 8, .Y, .R 6, .Y, .Y, .R 2, .Y, .R 3, .Y, .Y, .R 2, .Y]⟩

end FourColor

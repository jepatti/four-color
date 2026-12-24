import More.Small
import F327.Spec

set_option maxRecDepth 1000000

/-! The members that are too small for the general argument, one by one. -/
open Fam
namespace F327

/-- the member with a hub of 5 sides -/
def five : FCT.Dred.Conf :=
  closed 10 [.R 3, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y]
/-- the member with a hub of 6 sides -/
def six : FCT.Dred.Conf :=
  closed 11 [.R 1, .H, .R 3, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y]
closed_reduce five
closed_reduce six

namespace Odd
member_reduce 1
member_reduce 2
end Odd
end F327

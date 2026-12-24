import More.Small
import F12.Spec

set_option maxRecDepth 1000000

/-! The members that are too small for the general argument, one by one. -/
open Fam
namespace F12

/-- the member with a hub of 6 sides -/
def six : FCT.Dred.Conf :=
  closed 9 [.H, .R 1, .H, .R 7, .H, .R 1, .H, .R 7, .Y, .R 1, .H, .R 1, .H, .R 6, .Y, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y]
/-- the member with a hub of 7 sides -/
def seven : FCT.Dred.Conf :=
  closed 10 [.H, .R 9, .H, .R 1, .H, .R 8, .Y, .H, .R 1, .H, .R 7, .Y, .R 1, .H, .R 1, .H, .R 6, .Y, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y]
closed_reduce six
closed_reduce seven

namespace Even
member_reduce 1
member_reduce 2
end Even
end F12

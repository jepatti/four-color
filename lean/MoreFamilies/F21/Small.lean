import More.Small
import F21.Spec

set_option maxRecDepth 1000000

/-! The members that are too small for the general argument, one by one. -/
open Fam
namespace F21

/-- the member with a hub of 6 sides -/
def six : FCT.Dred.Conf :=
  closed 11 [.H, .R 1, .H, .R 9, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 5, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y]
/-- the member with a hub of 7 sides -/
def seven : FCT.Dred.Conf :=
  closed 12 [.H, .R 11, .H, .R 1, .H, .R 10, .Y, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 5, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y]
closed_reduce six
closed_reduce seven

namespace Even
member_reduce 1
member_reduce 2
end Even
end F21

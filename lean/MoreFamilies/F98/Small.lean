import More.Small
import F98.Spec

set_option maxRecDepth 1000000

/-! The members that are too small for the general argument, one by one. -/
open Fam
namespace F98

/-- the member with a hub of 6 sides -/
def six : FCT.Dred.Conf :=
  closed 11 [.H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .Y]
/-- the member with a hub of 7 sides -/
def seven : FCT.Dred.Conf :=
  closed 12 [.H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .Y]
closed_reduce six
closed_reduce seven

namespace Even
member_reduce 1
member_reduce 2
end Even
end F98

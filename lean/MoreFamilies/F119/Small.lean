import More.Small
import F119.Spec

set_option maxRecDepth 1000000

/-! The members that are too small for the general argument, one by one. -/
open Fam
namespace F119

/-- the member with a hub of 7 sides -/
def seven : FCT.Dred.Conf :=
  closed 11 [.R 1, .H, .R 1, .H, .R 1, .Y, .R 3, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y]
closed_reduce seven

namespace Even
member_reduce 1
member_reduce 2
end Even
end F119

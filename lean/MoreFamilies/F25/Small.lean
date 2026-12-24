import More.Small
import F25.Spec

set_option maxRecDepth 1000000

/-! The members that are too small for the general argument, one by one. -/
open Fam
namespace F25

/-- the member with a hub of 5 sides -/
def five : FCT.Dred.Conf :=
  closed 9 [.H, .R 1, .H, .R 7, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y]
/-- the member with a hub of 6 sides -/
def six : FCT.Dred.Conf :=
  closed 10 [.H, .R 9, .H, .R 1, .H, .R 8, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y]
closed_reduce five
closed_reduce six

namespace Even
member_reduce 1
member_reduce 2
end Even
end F25

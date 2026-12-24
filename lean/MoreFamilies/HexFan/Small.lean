import More.Small
import HexFan.Spec

set_option maxRecDepth 1000000

/-! The members that are too small for the general argument, one by one. -/
open Fam
namespace HexFan

/-- the member with a hub of 5 sides -/
def five : FCT.Dred.Conf :=
  closed 7 [.H, .R 1, .H, .R 5, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y]
/-- the member with a hub of 6 sides -/
def six : FCT.Dred.Conf :=
  closed 8 [.H, .R 7, .H, .R 1, .H, .R 6, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 1, .Y]
closed_reduce five
closed_reduce six

namespace Even
member_reduce 1
member_reduce 2
end Even
end HexFan

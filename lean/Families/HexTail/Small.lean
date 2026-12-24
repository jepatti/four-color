import Fam.Gen.Small
import HexTail.Spec

set_option maxRecDepth 1000000

open Fam
namespace HexTail

/-- the member with a hub of 6 sides -/
def six : FCT.Dred.Conf :=
  closed 8 [.H, .R 1, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y]
/-- the member with a hub of 7 sides -/
def seven : FCT.Dred.Conf :=
  closed 9 [.H, .R 8, .H, .R 8, .Y, .H, .R 7, .Y, .H, .R 6, .Y, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y]
closed_reducible six
closed_reducible seven

namespace Even
member_reducible 1
member_reducible 2
end Even
end HexTail

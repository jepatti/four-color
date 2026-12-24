import Fam.Gen.Small
import Heptagon.Spec

set_option maxRecDepth 1000000

open Fam
namespace Heptagon

/-- the member with a hub of 5 sides -/
def five : FCT.Dred.Conf :=
  closed 8 [.H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 6, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y]
/-- the member with a hub of 6 sides -/
def six : FCT.Dred.Conf :=
  closed 9 [.H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .H, .R 6, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y]
closed_reducible five
closed_reducible six

namespace Odd
member_reducible 1
member_reducible 2
end Odd
end Heptagon

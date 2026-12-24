import Wheels.Cmd

/-! The four kinds of wheel: every step is found by a search and checked by the kernel. -/

open Fam

namespace Wheels
namespace Pair
wheel_leads pair pair
end Pair
namespace OneOdd
wheel_leads oneOdd one
end OneOdd
namespace OneEven
wheel_leads oneEven one
end OneEven
namespace Six
wheel_leads six six
end Six
end Wheels

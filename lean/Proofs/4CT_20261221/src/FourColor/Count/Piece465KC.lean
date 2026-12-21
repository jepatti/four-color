import FourColor.Count.Piece465Defs

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem cctP_eq : contractCtree cfP = some cctP := by decide +kernel

end Piece465
end Count
end FourColor

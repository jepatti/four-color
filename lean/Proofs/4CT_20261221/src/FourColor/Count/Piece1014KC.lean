import FourColor.Count.Piece1014Defs

namespace FourColor
namespace Count
namespace Piece1014

set_option maxRecDepth 100000 in
theorem cctP_eq : contractCtree cfP = some cctP := by decide +kernel

end Piece1014
end Count
end FourColor

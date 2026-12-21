import FourColor.Count.Piece186Defs

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem cctP_eq : contractCtree cfP = some cctP := by decide +kernel

end Piece186
end Count
end FourColor

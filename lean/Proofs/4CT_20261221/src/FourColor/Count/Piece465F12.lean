import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat12 : gblocks_l12.flatten = ((allPrefs 6).drop 1568).take 289 := by
  decide +kernel

end Piece465
end Count
end FourColor

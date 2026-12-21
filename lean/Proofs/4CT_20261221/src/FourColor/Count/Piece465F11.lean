import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat11 : gblocks_l11.flatten = ((allPrefs 6).drop 1365).take 203 := by
  decide +kernel

end Piece465
end Count
end FourColor

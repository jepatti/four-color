import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat7 : gblocks_l7.flatten = ((allPrefs 6).drop 848).take 208 := by
  decide +kernel

end Piece465
end Count
end FourColor

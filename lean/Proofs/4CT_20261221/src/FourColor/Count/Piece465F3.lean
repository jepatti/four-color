import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat3 : gblocks_l3.flatten = ((allPrefs 6).drop 333).take 115 := by
  decide +kernel

end Piece465
end Count
end FourColor

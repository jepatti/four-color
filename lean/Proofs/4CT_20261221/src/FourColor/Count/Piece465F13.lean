import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat13 : gblocks_l13.flatten = ((allPrefs 6).drop 1857).take 240 := by
  decide +kernel

end Piece465
end Count
end FourColor

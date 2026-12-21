import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat16 : gblocks_l16.flatten = ((allPrefs 6).drop 2564).take 533 := by
  decide +kernel

end Piece465
end Count
end FourColor

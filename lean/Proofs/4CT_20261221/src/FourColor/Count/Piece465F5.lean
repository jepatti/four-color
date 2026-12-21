import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat5 : gblocks_l5.flatten = ((allPrefs 6).drop 546).take 175 := by
  decide +kernel

end Piece465
end Count
end FourColor

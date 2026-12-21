import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat1 : gblocks_l1.flatten = ((allPrefs 6).drop 97).take 116 := by
  decide +kernel

end Piece465
end Count
end FourColor

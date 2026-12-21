import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat19 : gblocks_l19.flatten = ((allPrefs 6).drop 3456).take 640 := by
  decide +kernel

end Piece465
end Count
end FourColor

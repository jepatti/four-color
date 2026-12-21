import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat8 : gblocks_l8.flatten = ((allPrefs 6).drop 1056).take 97 := by
  decide +kernel

end Piece465
end Count
end FourColor

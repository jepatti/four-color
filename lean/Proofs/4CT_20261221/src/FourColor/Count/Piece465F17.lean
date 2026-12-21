import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat17 : gblocks_l17.flatten = ((allPrefs 6).drop 3097).take 120 := by
  decide +kernel

end Piece465
end Count
end FourColor

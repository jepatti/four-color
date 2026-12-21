import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat10 : gblocks_l10.flatten = ((allPrefs 6).drop 1285).take 80 := by
  decide +kernel

end Piece465
end Count
end FourColor

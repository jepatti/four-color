import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat15 : gblocks_l15.flatten = ((allPrefs 6).drop 2257).take 307 := by
  decide +kernel

end Piece465
end Count
end FourColor

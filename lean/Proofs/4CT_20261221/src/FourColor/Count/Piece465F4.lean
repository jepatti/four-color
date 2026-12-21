import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat4 : gblocks_l4.flatten = ((allPrefs 6).drop 448).take 98 := by
  decide +kernel

end Piece465
end Count
end FourColor

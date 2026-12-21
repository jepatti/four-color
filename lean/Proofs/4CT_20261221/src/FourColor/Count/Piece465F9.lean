import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat9 : gblocks_l9.flatten = ((allPrefs 6).drop 1153).take 132 := by
  decide +kernel

end Piece465
end Count
end FourColor

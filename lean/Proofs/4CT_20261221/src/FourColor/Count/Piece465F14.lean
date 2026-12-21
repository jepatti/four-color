import FourColor.Count.Piece465G

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem gblocks_flat14 : gblocks_l14.flatten = ((allPrefs 6).drop 2097).take 160 := by
  decide +kernel

end Piece465
end Count
end FourColor

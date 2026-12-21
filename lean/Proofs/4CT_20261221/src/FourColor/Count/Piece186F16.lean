import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat16 : gblocks_l16.flatten = ((allPrefs 6).drop 2564).take 533 := by
  decide +kernel

end Piece186
end Count
end FourColor

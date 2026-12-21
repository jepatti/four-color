import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat11 : gblocks_l11.flatten = ((allPrefs 6).drop 1365).take 203 := by
  decide +kernel

end Piece186
end Count
end FourColor

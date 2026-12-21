import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat7 : gblocks_l7.flatten = ((allPrefs 6).drop 848).take 208 := by
  decide +kernel

end Piece186
end Count
end FourColor

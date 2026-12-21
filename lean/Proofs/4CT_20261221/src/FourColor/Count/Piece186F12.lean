import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat12 : gblocks_l12.flatten = ((allPrefs 6).drop 1568).take 289 := by
  decide +kernel

end Piece186
end Count
end FourColor

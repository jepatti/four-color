import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat4 : gblocks_l4.flatten = ((allPrefs 6).drop 448).take 98 := by
  decide +kernel

end Piece186
end Count
end FourColor

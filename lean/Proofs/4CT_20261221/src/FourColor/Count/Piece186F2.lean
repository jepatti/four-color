import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat2 : gblocks_l2.flatten = ((allPrefs 6).drop 213).take 120 := by
  decide +kernel

end Piece186
end Count
end FourColor

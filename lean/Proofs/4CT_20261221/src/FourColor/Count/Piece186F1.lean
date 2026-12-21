import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat1 : gblocks_l1.flatten = ((allPrefs 6).drop 97).take 116 := by
  decide +kernel

end Piece186
end Count
end FourColor

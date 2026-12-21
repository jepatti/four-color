import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat5 : gblocks_l5.flatten = ((allPrefs 6).drop 546).take 175 := by
  decide +kernel

end Piece186
end Count
end FourColor

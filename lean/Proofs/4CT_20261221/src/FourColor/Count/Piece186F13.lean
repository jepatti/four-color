import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat13 : gblocks_l13.flatten = ((allPrefs 6).drop 1857).take 240 := by
  decide +kernel

end Piece186
end Count
end FourColor

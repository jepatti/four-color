import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat3 : gblocks_l3.flatten = ((allPrefs 6).drop 333).take 115 := by
  decide +kernel

end Piece186
end Count
end FourColor

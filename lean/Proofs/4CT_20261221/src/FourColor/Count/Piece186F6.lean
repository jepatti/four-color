import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat6 : gblocks_l6.flatten = ((allPrefs 6).drop 721).take 127 := by
  decide +kernel

end Piece186
end Count
end FourColor

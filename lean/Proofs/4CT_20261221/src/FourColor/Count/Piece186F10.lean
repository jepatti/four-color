import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat10 : gblocks_l10.flatten = ((allPrefs 6).drop 1285).take 80 := by
  decide +kernel

end Piece186
end Count
end FourColor

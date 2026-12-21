import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat15 : gblocks_l15.flatten = ((allPrefs 6).drop 2257).take 307 := by
  decide +kernel

end Piece186
end Count
end FourColor

import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat19 : gblocks_l19.flatten = ((allPrefs 6).drop 3456).take 640 := by
  decide +kernel

end Piece186
end Count
end FourColor

import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat18 : gblocks_l18.flatten = ((allPrefs 6).drop 3217).take 239 := by
  decide +kernel

end Piece186
end Count
end FourColor

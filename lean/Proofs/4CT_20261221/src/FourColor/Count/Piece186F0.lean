import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat0 : gblocks_l0.flatten = ((allPrefs 6).drop 0).take 97 := by
  decide +kernel

end Piece186
end Count
end FourColor

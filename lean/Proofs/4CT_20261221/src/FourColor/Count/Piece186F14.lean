import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat14 : gblocks_l14.flatten = ((allPrefs 6).drop 2097).take 160 := by
  decide +kernel

end Piece186
end Count
end FourColor

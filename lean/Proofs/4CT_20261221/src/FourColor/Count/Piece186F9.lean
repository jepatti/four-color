import FourColor.Count.Piece186G

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem gblocks_flat9 : gblocks_l9.flatten = ((allPrefs 6).drop 1153).take 132 := by
  decide +kernel

end Piece186
end Count
end FourColor

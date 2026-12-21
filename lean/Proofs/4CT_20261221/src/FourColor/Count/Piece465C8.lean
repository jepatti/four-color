import FourColor.Count.Piece465Defs

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem cls24 : tblk24.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls25 : tblk25.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls26 : tblk26.all (fun p => (tracesFrom 11 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

end Piece465
end Count
end FourColor

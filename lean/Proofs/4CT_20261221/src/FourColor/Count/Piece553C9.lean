import FourColor.Count.Piece553Defs

namespace FourColor
namespace Count
namespace Piece553

set_option maxRecDepth 100000 in
theorem cls27 : tblk27.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls28 : tblk28.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls29 : tblk29.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

end Piece553
end Count
end FourColor

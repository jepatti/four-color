import FourColor.Count.Piece553Defs

namespace FourColor
namespace Count
namespace Piece553

set_option maxRecDepth 100000 in
theorem cls18 : tblk18.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls19 : tblk19.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cls20 : tblk20.all (fun p => (tracesFrom 10 p).all (clsPred ktP cctP wtP)) = true := by
  decide +kernel

end Piece553
end Count
end FourColor

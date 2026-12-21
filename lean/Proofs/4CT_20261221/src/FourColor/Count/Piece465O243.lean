import FourColor.Count.Piece465Defs

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem orb729 : gblk729.all (fun p => (gramsFrom 12 p).all (orbPred 12 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb730 : gblk730.all (fun p => (gramsFrom 12 p).all (orbPred 12 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb731 : gblk731.all (fun p => (gramsFrom 12 p).all (orbPred 12 ktP wtP)) = true := by
  decide +kernel

end Piece465
end Count
end FourColor

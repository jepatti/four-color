import FourColor.Count.Piece465Defs

namespace FourColor
namespace Count
namespace Piece465

set_option maxRecDepth 100000 in
theorem orb33 : gblk33.all (fun p => (gramsFrom 12 p).all (orbPred 12 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb34 : gblk34.all (fun p => (gramsFrom 12 p).all (orbPred 12 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb35 : gblk35.all (fun p => (gramsFrom 12 p).all (orbPred 12 ktP wtP)) = true := by
  decide +kernel

end Piece465
end Count
end FourColor

import FourColor.Count.Piece553Defs

namespace FourColor
namespace Count
namespace Piece553

set_option maxRecDepth 100000 in
theorem orb78 : gblk78.all (fun p => (gramsFrom 11 p).all (orbPred 11 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb79 : gblk79.all (fun p => (gramsFrom 11 p).all (orbPred 11 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb80 : gblk80.all (fun p => (gramsFrom 11 p).all (orbPred 11 ktP wtP)) = true := by
  decide +kernel

end Piece553
end Count
end FourColor

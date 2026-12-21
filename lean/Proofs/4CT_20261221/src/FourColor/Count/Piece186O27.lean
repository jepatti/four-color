import FourColor.Count.Piece186Defs

namespace FourColor
namespace Count
namespace Piece186

set_option maxRecDepth 100000 in
theorem orb81 : gblk81.all (fun p => (gramsFrom 12 p).all (orbPred 12 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb82 : gblk82.all (fun p => (gramsFrom 12 p).all (orbPred 12 ktP wtP)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem orb83 : gblk83.all (fun p => (gramsFrom 12 p).all (orbPred 12 ktP wtP)) = true := by
  decide +kernel

end Piece186
end Count
end FourColor

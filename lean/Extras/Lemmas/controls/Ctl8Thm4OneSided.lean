import FourColorGeometry.StromquistGameCert2
namespace FourColor
namespace Stromquist
open Color
-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false).
-- Claims that the one-sided strategy passes the check: the Theorem 4 certificate with every
-- left-anchor, double-anchor and wrap edge removed.
set_option maxRecDepth 100000 in
theorem ctl_one_sided :
    certOK2 (cert7.map fun s => { s with edges := s.edges.filter (·.1.2 < 1000) }) = true := by
  decide
end Stromquist
end FourColor

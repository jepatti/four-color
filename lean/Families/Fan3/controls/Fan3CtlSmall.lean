import FourColorGeometry.Fan3.Fan3
/-! Negative controls for the hub 6-11 certificates (the true checks are `Fan3S7.hgood`, `Fan3S7.hctr`, `Fan3S11.hctr`):
(1) claiming rank 0 for every trace must fail the GOOD check; (2) with no trace certified, the contract check must
fail; (3) dropping the contract edge must fail it too. -/
set_option maxRecDepth 100000
namespace FourColor
open FourColor.Bulk
theorem ctl_good7 : goodCheck Fan3S7.m (Fan3S7.R.map fun _ => 0) (fan3Prog 7) = false := by decide +kernel
theorem ctl_ctr7 : contractCheck (cfFan3 7) Fan3S7.m (Fan3S7.R.map fun _ => 2 ^ 3 ^ Fan3S7.m - 1) = false := by
  decide +kernel
theorem ctl_noctr11 : contractCheck ⟨true, [], fan3Prog 11⟩ Fan3S11.m Fan3S11.R = false := by decide +kernel
end FourColor

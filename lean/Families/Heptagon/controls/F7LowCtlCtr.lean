import FourColorGeometry.F7Low.S5
import FourColorGeometry.F7Low.S7
/-! Negative controls for the hub 5-7 certificates (the true checks are `F7Low.S5.hgood`, `S5.hctr`, `S7.hgood`,
`S7.hctr`): (1) claiming rank 0 for every trace (all planes zero) must fail the GOOD check; (2) with no trace
certified (all planes full), the contract check must fail; (3) dropping the contract edge must fail it too. -/
set_option maxRecDepth 100000
namespace FourColor.F7Low
open FourColor.Bulk
theorem ctl_good5 : goodCheck S5.m (S5.R.map fun _ => 0) f7Low5.prog = false := by decide +kernel
theorem ctl_good7 : goodCheck S7.m (S7.R.map fun _ => 0) f7Low7.prog = false := by decide +kernel
theorem ctl_ctr5 : contractCheck f7Low5 S5.m (S5.R.map fun _ => 2 ^ 3 ^ S5.m - 1) = false := by decide +kernel
theorem ctl_ctr7 : contractCheck f7Low7 S7.m (S7.R.map fun _ => 2 ^ 3 ^ S7.m - 1) = false := by decide +kernel
theorem ctl_noctr5 : contractCheck ⟨false, [], f7Low5.prog⟩ S5.m S5.R = false := by decide +kernel
end FourColor.F7Low

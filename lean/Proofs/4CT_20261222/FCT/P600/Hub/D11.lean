module

public import FCT.P600.Hub.D11.Data
import FCT.P600.Hub.D11.W0
import FCT.P600.Hub.D11.U0
import FCT.Wheel.Setup

public section

set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 0
namespace FCT.P600.H11
open FCT.Near FCT.Wheel
hub_bound 11 rules cfgs 1 12 1 8
end FCT.P600.H11

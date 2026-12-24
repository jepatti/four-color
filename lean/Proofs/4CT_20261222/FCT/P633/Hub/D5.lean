module

public import FCT.P633.Hub.D5.Data
import FCT.P633.Hub.D5.W0
import FCT.P633.Hub.D5.U0
import FCT.Wheel.Setup

public section

set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 0
namespace FCT.P633.H5
open FCT.Near FCT.Wheel
hub_bound 5 rules cfgs 1 1 1 4
end FCT.P633.H5

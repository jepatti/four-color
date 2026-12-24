module

public import FCT.P542.Hub.D6.Data
import FCT.P542.Hub.D6.W0
import FCT.P542.Hub.D6.U0
import FCT.Wheel.Setup

public section

set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 0
namespace FCT.P542.H6
open FCT.Near FCT.Wheel
hub_bound 6 rules cfgs 1 2 1 8
end FCT.P542.H6

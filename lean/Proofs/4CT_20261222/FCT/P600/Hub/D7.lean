module

public import FCT.P600.Hub.D7.Data
import FCT.P600.Hub.D7.W0
import FCT.P600.Hub.D7.W1
import FCT.P600.Hub.D7.W2
import FCT.P600.Hub.D7.W3
import FCT.P600.Hub.D7.W4
import FCT.P600.Hub.D7.W5
import FCT.P600.Hub.D7.U0
import FCT.P600.Hub.D7.U1
import FCT.P600.Hub.D7.U2
import FCT.P600.Hub.D7.U3
import FCT.P600.Hub.D7.U4
import FCT.P600.Hub.D7.U5
import FCT.Wheel.Setup

public section

set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 0
namespace FCT.P600.H7
open FCT.Near FCT.Wheel
hub_bound 7 rules cfgs 6 20 6 8
end FCT.P600.H7

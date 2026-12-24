module

public import FCT.P600.Hub.D8.Data
import FCT.P600.Hub.D8.W0
import FCT.P600.Hub.D8.W1
import FCT.P600.Hub.D8.W2
import FCT.P600.Hub.D8.W3
import FCT.P600.Hub.D8.W4
import FCT.P600.Hub.D8.W5
import FCT.P600.Hub.D8.W6
import FCT.P600.Hub.D8.W7
import FCT.P600.Hub.D8.U0
import FCT.P600.Hub.D8.U1
import FCT.P600.Hub.D8.U2
import FCT.P600.Hub.D8.U3
import FCT.P600.Hub.D8.U4
import FCT.Wheel.Setup

public section

set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 0
namespace FCT.P600.H8
open FCT.Near FCT.Wheel
hub_bound 8 rules cfgs 8 20 5 8
end FCT.P600.H8

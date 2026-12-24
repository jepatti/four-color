module

public import FCT.P633.Hub.D9.Data
import FCT.P633.Hub.D9.W0
import FCT.P633.Hub.D9.W1
import FCT.P633.Hub.D9.W2
import FCT.P633.Hub.D9.W3
import FCT.P633.Hub.D9.W4
import FCT.P633.Hub.D9.W5
import FCT.P633.Hub.D9.W6
import FCT.P633.Hub.D9.W7
import FCT.P633.Hub.D9.W8
import FCT.P633.Hub.D9.W9
import FCT.P633.Hub.D9.U0
import FCT.P633.Hub.D9.U1
import FCT.P633.Hub.D9.U2
import FCT.Wheel.Setup

public section

set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 0
namespace FCT.P633.H9
open FCT.Near FCT.Wheel
hub_bound 9 rules cfgs 10 20 3 8
end FCT.P633.H9

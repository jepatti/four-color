module

public import FCT.P542.Hub.D11.Data
import FCT.Wheel.Setup

public section

set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 0
namespace FCT.P542.H11
open FCT.Near
hub_use 11 cfgs 0 8
end FCT.P542.H11

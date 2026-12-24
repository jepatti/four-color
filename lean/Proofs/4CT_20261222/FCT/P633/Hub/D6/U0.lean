module

public import FCT.P633.Hub.D6.Data
import FCT.Wheel.Setup

public section

set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 0
namespace FCT.P633.H6
open FCT.Near
hub_use 6 cfgs 0 8
end FCT.P633.H6

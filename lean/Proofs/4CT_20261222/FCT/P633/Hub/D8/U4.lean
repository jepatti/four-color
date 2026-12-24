module

public import FCT.P633.Hub.D8.Data
import FCT.Wheel.Setup

public section

set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 0
namespace FCT.P633.H8
open FCT.Near
hub_use 8 cfgs 4 8
end FCT.P633.H8

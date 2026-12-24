module

public import FCT.Wheel.Bounds
public import FCT.P633.Data
public import FCT.Wheel.Rows
import FCT.Wheel.Krfl
meta import FCT.Wheel.Setup
meta import FCT.P633.Data

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace FCT.P633.H11
open FCT.LD FCT.Cap FCT.Map FCT.Wheel FCT.Near
hub_data 11 rules cfgs 12 8
end FCT.P633.H11

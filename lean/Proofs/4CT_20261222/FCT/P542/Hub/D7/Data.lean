module

public import FCT.Wheel.Bounds
public import FCT.P542.Data
public import FCT.Wheel.Rows
import FCT.Wheel.Krfl
meta import FCT.Wheel.Setup
meta import FCT.P542.Data

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace FCT.P542.H7
open FCT.LD FCT.Cap FCT.Map FCT.Wheel FCT.Near
hub_data 7 rules cfgs 960 48
end FCT.P542.H7

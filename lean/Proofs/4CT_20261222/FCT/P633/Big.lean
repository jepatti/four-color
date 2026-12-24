module

public import FCT.P633.Data
public import FCT.Wheel.Bounds
public import FCT.Wheel.Rows
meta import FCT.Wheel.Setup
meta import FCT.P633.Data

@[expose] public section

/-! Hubs of degree at least 12: the data, found by a search and checked by the kernel. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace FCT.P633.HBig
open FCT.LD FCT.Cap FCT.Map FCT.Wheel FCT.Near
big_data rules cfgs
end FCT.P633.HBig

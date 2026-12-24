module

public import FCT.P542.Hub.D7.Data
public import FCT.Wheel.Settled
import FCT.Wheel.Krfl
meta import FCT.Wheel.ShareCmd
meta import FCT.P542.Data

@[expose] public section

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
namespace FCT.P542.H7
open FCT.LD FCT.Cap FCT.Map FCT.Wheel FCT.Near
share_data 7 RulesData.all share 480
end FCT.P542.H7

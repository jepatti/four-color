module

public import FCT.P542.Native.D8.Data
import FCT.P542.Hub.D8
import FCT.P542.Native.D8.V0
import FCT.P542.Native.D8.V1
import FCT.P542.Native.D8.V2
import FCT.P542.Native.D8.V3
import FCT.P542.Native.D8.V4
import FCT.P542.Native.D8.V5
import FCT.P542.Native.D8.V6
import FCT.P542.Native.D8.V7
import FCT.Wheel.ShareCmd

public section

set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 0
namespace FCT.P542.H8
open FCT.Near FCT.Wheel
share_settled 8 RulesData.all share cfgs 8 64
end FCT.P542.H8

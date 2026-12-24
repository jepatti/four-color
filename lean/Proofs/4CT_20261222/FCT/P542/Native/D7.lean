module

public import FCT.P542.Native.D7.Data
import FCT.P542.Hub.D7
import FCT.P542.Native.D7.V0
import FCT.P542.Native.D7.V1
import FCT.P542.Native.D7.V2
import FCT.P542.Native.D7.V3
import FCT.P542.Native.D7.V4
import FCT.P542.Native.D7.V5
import FCT.P542.Native.D7.V6
import FCT.P542.Native.D7.V7
import FCT.P542.Native.D7.V8
import FCT.P542.Native.D7.V9
import FCT.Wheel.ShareCmd

public section

set_option maxRecDepth 1000000
set_option Elab.async false
set_option maxHeartbeats 0
namespace FCT.P542.H7
open FCT.Near FCT.Wheel
share_settled 7 RulesData.all share cfgs 10 48
end FCT.P542.H7

import FCT.P542.Hub.D7.Data
import FCT.Wheel.Settled
import FCT.Wheel.Krfl
import FCT.Wheel.ShareCmd
import FCT.P542.Data

/-! Run by hand: `lake env lean Tests/WrongShare.lean`. The first three commands must fail with "too much charge" (no share rule, a twelfth of its
lines left out, one of the configurations left out), the last with "may be sent too much" (a line for every country of degree 7). -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open FCT FCT.LD FCT.Cap FCT.Map FCT.Wheel FCT.Near
def fewer : List Rule := RulesData.all ++ P542.share.drop 455
def short : List FCT.Dred.Conf := P542.cfgs.drop 1
def loose : List Rule := shareRule 7 [] :: P542.share
namespace A
hub_data 7 RulesData.all P542.cfgs 4 4
end A
namespace B
hub_data 7 fewer P542.cfgs 4 4
end B
namespace C
hub_data 7 P542.rules short 4 4
end C
namespace FCT.P542.H7
share_data 7 RulesData.all loose 4
end FCT.P542.H7

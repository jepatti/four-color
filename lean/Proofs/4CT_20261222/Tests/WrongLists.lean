import FCT.Wheel.Setup
import FCT.P633.Data
import FCT.P600.Data

/-! Run by hand: `lake env lean Tests/WrongLists.lean`. All commands must fail with "too much charge": a configuration left out, a rule left out,
a rule counted twice, and the 600 configurations without the 19 new ones. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open FCT FCT.LD FCT.Cap FCT.Map FCT.Wheel FCT.Near
def short : List FCT.Dred.Conf := P633.cfgs.drop 1
def fewer : List Rule := RulesData.all.drop 1
def twice : List Rule := RulesData.all ++ RulesData.all.take 4
def old : List FCT.Dred.Conf := P600.cfgs.take 581
namespace A
hub_data 7 RulesData.all short 4 4
end A
namespace B
hub_data 5 fewer P633.cfgs 1 4
end B
namespace C
hub_data 8 twice P633.cfgs 4 4
end C
namespace D
hub_data 7 RulesData.all old 4 4
end D

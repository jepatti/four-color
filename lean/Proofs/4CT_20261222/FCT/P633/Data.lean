module

public import FCT.Cfg
public import FCT.RulesData
public meta import FCT.RulesData
meta import FCT.Cfg.Make

@[expose] public section

/-! The 633 configurations and the 32 rules of Robertson, Sanders, Seymour and Thomas. -/
namespace FCT.P633
pick_configs 633

abbrev rules : List FCT.Map.Rule := RulesData.all
end FCT.P633

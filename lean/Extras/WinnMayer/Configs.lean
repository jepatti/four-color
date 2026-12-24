module

public import FCT.Conf
public import WinnMayer.Table
public meta import WinnMayer.Table
meta import FCT.Cfg.Make

@[expose] public section

/-! The configurations of `WinnMayer.Table` as maps, made from the table: `c0, c1, …` and their list `cfgs`. -/

set_option maxRecDepth 100000
namespace WinnMayer
configurations table
end WinnMayer

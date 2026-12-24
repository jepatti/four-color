module

public import FCT.Conf
public import Wheels.Single.Table
public meta import Wheels.Single.Table
meta import FCT.Cfg.Make

@[expose] public section

/-! The wheels of `Wheels.Single.Table` as maps, made from the table: `c0, c1, …` and their list `cfgs`. -/

set_option maxRecDepth 100000
namespace Wheels.Single
configurations table
end Wheels.Single

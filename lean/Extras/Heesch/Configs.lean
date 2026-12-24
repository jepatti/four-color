module

public import FCT.Conf
public import Heesch.Table
public meta import Heesch.Table
meta import FCT.Cfg.Make

@[expose] public section

/-! The configurations of `Heesch.Table` as maps, made from the table: `c0, c1, …` and their list `cfgs`. -/

set_option maxRecDepth 100000
namespace Heesch
configurations table
end Heesch

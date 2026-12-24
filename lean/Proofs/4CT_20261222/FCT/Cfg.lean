module

public import FCT.Conf
meta import FCT.Cfg.Make
meta import FCT.Cfg.Table

/-! The configurations as maps, made from the table: `c0, c1, …` and their list `cfgs`. -/

@[expose] public section

namespace FCT.Cfg
configurations table
end FCT.Cfg

module

public import FCT.P633.Hub.D5.Data
public import FCT.Bulk.Crit
public import FCT.Cfg

/-!
# Negative controls

The kernel checks answer `false` when something they need is taken away.
-/
set_option maxRecDepth 1000000
namespace FCT.Controls
open FCT.P633 FCT.Dred FCT.Wheel FCT.Near FCT.Bulk

/-- hubs of degree 5 without the configurations: some word has too much charge -/
example : walk { H5.K with lo := 0, hi := 5 ^ H5.K.p } 4 0 0 H5.K.A [H5.tP] [H5.tG] [Tr.nil] = false := by decide +kernel
/-- hubs of degree 5 that receive one unit more from nowhere: the same -/
example : walk { H5.K with lo := 0, hi := 5 ^ H5.K.p } 4 0 0 H5.K.A [build 4 (pad (H5.K.A + 1) (turns 5 5 H5.P))] [H5.tG] [H5.tC] = false := by
  decide +kernel
/-- the control for the two above -/
example : walk { H5.K with lo := 0, hi := 5 ^ H5.K.p } 4 0 0 H5.K.A [H5.tP] [H5.tG] [H5.tC] = true := by decide +kernel

/-- a placement moved to another configuration is refused -/
example : useB P633.cfgs 5 ((H5.E.getD 0 default).1 + 1, (H5.E.getD 0 default).2) = false := by decide +kernel
example : useB P633.cfgs 5 (H5.E.getD 0 default) = true := by decide +kernel

/-- a configuration with one wrong entry in a table is not well formed -/
example : validP { Cfg.c0 with eL := Cfg.c0.eL.set 1 0 } = false := by decide +kernel
example : validP { Cfg.c0 with ringL := Cfg.c0.ringL.reverse } = false := by decide +kernel
example : validP Cfg.c0 = true := by decide +kernel

end FCT.Controls

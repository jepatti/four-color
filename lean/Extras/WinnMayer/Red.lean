import FCT.Bulk.Crit
import WinnMayer.Configs
import WinnMayer.Table
import FCT.Ring
import Around.Cmd
import Wheels.Main
import Wheels.Rename

/-! Every configuration of the table is reducible. The hexagon with six hexagons around it is one of the wheels of `Wheels.Main`. -/

set_option maxRecDepth 1000000
set_option Elab.async false
namespace WinnMayer
reduce_table table 0 to 9
reduce_table table 11 to 17

theorem usable10 : FCT.Near.Usable c10 where
  valid := by decide +kernel
  good := by decide +kernel
  red := Wheels.reducible_rename (B := (Wheels.ofSizes (List.replicate 6 6)).conf) (l := Wheels.names c10 (Wheels.ofSizes (List.replicate 6 6)).conf 54)
    (by decide +kernel) (Wheels.reducible_six (by decide) (by decide))

join_table cfgs
end WinnMayer

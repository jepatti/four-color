module

public import Bernhart.Turn
public import Bernhart.TableCmd
public meta import Bernhart.TableCmd

@[expose] public section

/-! # The Kempe table for seven hexagons -/

namespace Bernhart.Hex7
open Fam Fam.Color KempeSearch

def tg : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false, true]
def gd := gdB false tg
def act := turn
ring_table job7
ring_check 0 of 1
ring_join 1

end Bernhart.Hex7

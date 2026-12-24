module

public import Bernhart.Turn
public import Bernhart.TableCmd
public meta import Bernhart.TableCmd

@[expose] public section

/-! # The Kempe table for nine hexagons, checked in the files `Nine1` to `Nine8` -/

namespace Bernhart.Hex9
open Fam Fam.Color KempeSearch

def tg : List Bool := [true, false, true, false, true, false, true, false, true, false, true, false, true, false, true, false, true]
def gd := gdB false tg
def act := turn
ring_table job9

end Bernhart.Hex9

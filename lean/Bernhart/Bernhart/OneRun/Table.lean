module

public import Bernhart.Fold
public import Bernhart.TableCmd
public meta import Bernhart.TableCmd

@[expose] public section

/-!
# The two starting wheels of the families with one long run

`R113`: the wheel 6 5 6 5 6 5, ring word `0 e f 0 a 0 b 0 d` with the middle places `e`, `a` and the third `0`. `R313`: the wheel 6 5 5 5 6 5 6 5, ring word
`0 e f 0 l 0 a 0 b 0 d`. The hub is pinned to the color of the first place, so the run that ends at the first place may be any longer.
-/

namespace Bernhart
open Fam Fam.Color KempeSearch

namespace R113
def tg : List Bool := [true, false, false, true, false, false, true, false]
def gd := gdB true tg
def act (_ : ℕ) (t : List Color) := t
ring_table job113
ring_check 0 of 1
ring_join 1
end R113

namespace R313
def tg : List Bool := [true, false, false, false, false, true, false, false, true, false]
def gd := gdB true tg
def act (_ : ℕ) (t : List Color) := t
ring_table job313
ring_check 0 of 1
ring_join 1
end R313

end Bernhart

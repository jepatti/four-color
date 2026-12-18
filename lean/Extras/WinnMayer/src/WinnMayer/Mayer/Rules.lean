import FourColor.Part

/-!
# Discharging rules of the Mayer-case proof (mirror-symmetric)

Each part is read around the source; one unit goes to the face of its subpart 2 (the port's
convention).  Hat `k` of a part lies between spokes `k - 1` and `k`.

* A pentagon gives 10 to an adjacent heptagon whose two common neighbors are hexagons and whose two
  far spokes are pentagons or hexagons, and 5 when the far spokes are a hexagon and a heptagon.
-/

namespace FourColor.WinnMayer.Mayer

open FourColor FourColor.Part FourColor.PRange

/-- Adjacent heptagon, far spokes in {5,6}: weight 10. -/
def rAdj : Part := cons pr56 pr59 <| cons pr66 pr59 <| cons pr77 pr59 <| cons pr66 pr59 <| cons pr56 pr59 nil
/-- Adjacent heptagon, far spokes 6 and 7 (both orders): weight 5 each. -/
def rAdj67 : Part := cons pr66 pr59 <| cons pr66 pr59 <| cons pr77 pr59 <| cons pr66 pr59 <| cons pr77 pr59 nil
def rAdj76 : Part := cons pr77 pr59 <| cons pr66 pr59 <| cons pr77 pr59 <| cons pr66 pr59 <| cons pr66 pr59 nil

/-- The rules with multiplicity: adjacent transfers only. -/
def mayerDrules : List Part :=
  List.replicate 10 rAdj ++ List.replicate 5 rAdj67 ++ List.replicate 5 rAdj76

end FourColor.WinnMayer.Mayer

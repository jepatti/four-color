module

public import FCT.P542.Main
public import FCT.Native
public import FCT.P542.Data
public import FCT.RulesData
import FCT.P542.Native.D7
import FCT.P542.Native.D8
import FCT.P542.Usable
import FCT.P542.Hub.D5
import FCT.P542.Hub.D6
import FCT.P542.Hub.D7
import FCT.P542.Hub.D8
import FCT.P542.Hub.D9
import FCT.P542.Hub.D10
import FCT.P542.Hub.D11
import FCT.P542.Big
import RP.Finite

/-!
# The four color theorem with 542 configurations and the share rule as a second round

Here the lines of the share rule are not rules of their own. The rules of Robertson, Sanders, Seymour and Thomas are applied first; then
every country that still has too much charge, and only such a country, sends one unit along every line that describes it
(`Map.Scheme.native`). The bounds come from those for the list with all lines written out, and from `H7.settled`, `H8.settled`:
a country with a line that cannot have too much charge after the first round never does, whatever it is sent.
-/

public section
namespace FCT.P542
open Map

/-- no line is about countries with `n` neighbors, if `n` is not 7 or 8 -/
theorem unshared {n : ℕ} (h : share.all (fun R => R.cons.any (fun c => Nat.beq c.1 0 && !inR (Map.cap n) c)) = true) : Settled n RulesData.all share :=
  Settled.of_none h

/-- **The four color theorem**, with the share rule as a second round. -/
theorem fourColor_native : FourColorStatement :=
  (Scheme.native RulesData.all share).fourColor_of_hubs
    (native_bound (H5.bound usable) (unshared (by decide +kernel))) (native_bound (H6.bound usable) (unshared (by decide +kernel)))
    (native_bound (H7.bound usable) (H7.settled usable)) (native_bound (H8.bound usable) (H8.settled usable))
    (native_bound (H9.bound usable) (unshared (by decide +kernel))) (native_bound (H10.bound usable) (unshared (by decide +kernel)))
    (native_bound (H11.bound usable) (unshared (by decide +kernel)))
    (native_bound_of (HBig.bound usable) (fun n hn => unshared (by rw [show Map.cap n = 12 from min_eq_right hn]; decide +kernel)))

theorem fourColor_native_graph {V : Type} [Finite V] {G : SimpleGraph V} (E : Graph.RotationSystem G) (hP : E.Planar) :
    G.Colorable 4 := Graph.colorable_four_of_planar fourColor_native E hP

theorem fourColor_native_plane : RP.FourColorTheorem := RP.fourColorTheorem_of_fct fourColor_native

end FCT.P542

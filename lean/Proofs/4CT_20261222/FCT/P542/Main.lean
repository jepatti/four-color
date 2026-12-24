module

public import FCT.GraphConverse
public import FCT.PlanarGraph
public import RP.Statement
import RP.Finite
import FCT.P542.Usable
import FCT.P542.Hub.D5
import FCT.P542.Hub.D6
import FCT.P542.Hub.D7
import FCT.P542.Hub.D8
import FCT.P542.Hub.D9
import FCT.P542.Hub.D10
import FCT.P542.Hub.D11
import FCT.P542.Big

/-!
# The four color theorem with 542 configurations and a share rule, written out as rules

`fourColor` is about combinatorial maps, `fourColor_graph` about planar graphs, `fourColor_plane` about maps in the real plane.
-/

public section
namespace FCT.P542

/-- **The four color theorem**: every planar map without a bridge can be colored with four colors. -/
theorem fourColor : FourColorStatement :=
  (Map.Scheme.ofRules rules).fourColor_of_hubs (H5.bound usable) (H6.bound usable) (H7.bound usable) (H8.bound usable)
    (H9.bound usable) (H10.bound usable) (H11.bound usable) (HBig.bound usable)

/-- **The four color theorem for graphs**: every finite graph drawn in the plane can be colored with four colors. -/
theorem fourColor_graph {V : Type} [Finite V] {G : SimpleGraph V} (E : Graph.RotationSystem G) (hP : E.Planar) :
    G.Colorable 4 := Graph.colorable_four_of_planar fourColor E hP

/-- **The four color theorem in the plane**: every map of open connected countries in `ℝ × ℝ` can be colored with four colors. -/
theorem fourColor_plane : RP.FourColorTheorem := RP.fourColorTheorem_of_fct fourColor

end FCT.P542

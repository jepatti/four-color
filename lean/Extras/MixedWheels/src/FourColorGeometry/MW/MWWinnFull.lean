import FourColorGeometry.MW.MWWinn
import WinnMayer.Winn.Final6

/-! # Winn's lemma, complete

In a minimal counterexample every face of arity 5 or 6 has a neighbor of arity at least 7
(dual: every vertex of degree 5 or 6 touches a vertex of degree at least 7).  No exception:
the hexagon surrounded by six hexagons is excluded by `hexagon_not_all_six`. -/

namespace FourColor.MW

open FourColor FourColor.Hypermap

theorem minor_touches_major {D : Type} [Finite D] {G : Hypermap D}
    (hmin : G.MinimalCounterExample) (x : D) (hx : G.arity x ≤ 6) :
    ∃ j, 7 ≤ G.arity (G.edge (G.face^[j] x)) := by
  rcases WinnMayer.Winn.minor_touches_major hmin x hx with h | ⟨h6, hall⟩
  · exact h
  · exact (hexagon_not_all_six hmin x h6 hall).elim

end FourColor.MW

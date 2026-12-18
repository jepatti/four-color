import FourColorGeometry.Shape.StepH

/-! # The steps `R`, `Y`, `H` on a pointed map given by its fields

`ecpR_mk`, `ecpY_mk`, `ecpH_mk`: each step applied to `⟨D, _, _, G, x⟩` is again a pointed map given by its
fields, with map `G`, `yM G x`, `hM G x`. Rewriting with them one step at a time turns a long chain of steps on a
pointed map into the hypermap-level form used by the ring lemmas; asking the unifier to do it in one go times out. -/

namespace FourColor

open Hypermap

variable {D : Type} [fin : Finite D] [dec : DecidableEq D]

theorem ecpR_mk (G : Hypermap D) (x : D) (k : ℕ) :
    (PointedMap.mk D fin dec G x).ecpR k = PointedMap.mk D fin dec G (G.ecpRPoint x k) := rfl

theorem ecpY_mk (G : Hypermap D) (x : D) :
    (PointedMap.mk D fin dec G x).ecpY =
      PointedMap.mk (EcpDart (EcpDart D)) inferInstance inferInstance (yM G x) .X := rfl

theorem ecpH_mk (G : Hypermap D) (x : D) :
    (PointedMap.mk D fin dec G x).ecpH =
      PointedMap.mk (EcpDart (EcpDart (EcpDart D))) inferInstance inferInstance (hM G x) .X := rfl

end FourColor

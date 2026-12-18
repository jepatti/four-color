import FourColorGeometry.Shape.FarYY

/-! # What an `H` step does to the ring list and to the darts that leave the ring

For a hypermap `G` with base dart `x` and ring `m1 :: m2 :: l`: the ring after an `H` step (`hM_ring`), and the
`node` of each of the six darts that are off the ring afterwards (`hM_node_*`), and of the old darts off the ring
(`hM_off`). With `yM_*` (`Shape/FarYY`) these are the inputs `PIso.ofRing` needs for programs built from `R`, `Y`
and `H`. -/

namespace FourColor

open Hypermap

set_option linter.unusedSectionVars false

variable {D : Type} [Finite D] [DecidableEq D]

/-- The map of an `H` step (its base dart is `.X`). -/
noncomputable abbrev hM (G : Hypermap D) (x : D) : Hypermap (EcpDart (EcpDart (EcpDart D))) :=
  ecpNMap (yM G x) .X

section H
variable {G : Hypermap D} {x : D} {m1 m2 : D} {l : List D} (h : G.cpring x = m1 :: m2 :: l)
include h

theorem yM_ring2 : (yM G x).cpring .X =
    .icp .Xe :: .X :: .icp (.icp m2) :: (l.map EcpDart.icp).map EcpDart.icp := yM_ring h

theorem hM_ring : (hM G x).cpring .X =
    .icp (.icp .Xe) :: .X :: ((l.map EcpDart.icp).map EcpDart.icp).map EcpDart.icp :=
  ecpN_ring (yM_ring2 h)

theorem hM_node_X : (hM G x).node (.icp .X) = .Xe := ecpN_node_b (yM_ring2 h)

theorem hM_node_Xe : (hM G x).node .Xe = .icp (.icp (.icp m2)) := ecpN_node_Xe (yM_ring2 h)

theorem hM_node_m2 : (hM G x).node (.icp (.icp (.icp m2))) = .icp .X := ecpN_node_c (yM_ring2 h)

theorem hM_node_yXe : (hM G x).node (.icp .Xe) = .icp (.icp (.icp m1)) := by
  rw [show (hM G x).node (.icp .Xe) = .icp ((yM G x).node .Xe) from
    ecpN_off (G := yM G x) (x₀ := .X) (by rw [yM_ring2 h]; simp), yM_node_Xe h]

theorem hM_node_yX : (hM G x).node (.icp (.icp .X)) = .icp .Xe := by
  rw [show (hM G x).node (.icp (.icp .X)) = .icp ((yM G x).node (.icp .X)) from
    ecpN_off (G := yM G x) (x₀ := .X) (by rw [yM_ring2 h]; simp), yM_node_X h]

theorem hM_node_m1 : (hM G x).node (.icp (.icp (.icp m1))) = .icp (.icp .X) := by
  have hnd : (m1 :: m2 :: l).Nodup := h ▸ nodup_cpring
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rw [show (hM G x).node (.icp (.icp (.icp m1))) = .icp ((yM G x).node (.icp (.icp m1))) from
    ecpN_off (G := yM G x) (x₀ := .X) (by rw [yM_ring2 h]; simp [hnd.1.1, hnd.1.2]), yM_node_m h]

theorem hM_off {y : D} (hy : y ∉ G.cpring x) :
    (hM G x).node (.icp (.icp (.icp y))) = .icp (.icp (.icp (G.node y))) := by
  have hy' := hy
  rw [h] at hy'
  simp only [List.mem_cons, not_or] at hy'
  rw [show (hM G x).node (.icp (.icp (.icp y))) = .icp ((yM G x).node (.icp (.icp y))) from
    ecpN_off (G := yM G x) (x₀ := .X) (by rw [yM_ring2 h]; simp [hy'.2.1, hy'.2.2]), yM_off hy]

end H

end FourColor


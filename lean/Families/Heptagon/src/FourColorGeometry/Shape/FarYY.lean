import FourColorGeometry.Shape.StepTrace
import FourColorGeometry.Shape.RingIso

/-! # Two `Y` steps at different places of the ring commute, on top of any map (method test)

`farYY`: on a pointed map whose ring starts `m1 :: m2 :: m3 :: rest`, "a `Y` step here, then a `Y` step three
places on" and "the same two `Y` steps in the other order" give pointed-isomorphic maps. The isomorphism swaps
the two pairs of new layers and fixes every old dart. Proof: ring lists of both sides (`yM_ring`), the nodes
that left the ring (`yM_node_*`, `yM_off`), then `PIso.ofRing`. Everything is stated for a hypermap and a base
dart, so that an `R` step only changes the base dart and no type changes. It is the pattern for the two general
identities that join the nested program `f7G` to `f7Prog`. -/

namespace FourColor

open Hypermap

set_option linter.unusedSectionVars false

theorem rot_app {α : Type} (l1 l2 : List α) (n : ℕ) (hn : n = l1.length) : (l1 ++ l2).rotate n = l2 ++ l1 := by
  subst hn; exact List.rotate_append_length_eq l1 l2

theorem rot3 {α : Type} (a b c : α) (l : List α) : (a :: b :: c :: l).rotate 3 = l ++ [a, b, c] :=
  rot_app [a, b, c] l 3 rfl

theorem rot2 {α : Type} (a b : α) (l : List α) : (a :: b :: l).rotate 2 = l ++ [a, b] :=
  rot_app [a, b] l 2 rfl

variable {D : Type} [Finite D] [DecidableEq D]

/-- The map of a `Y` step (its base dart is `.X`). -/
noncomputable abbrev yM (G : Hypermap D) (x : D) : Hypermap (EcpDart (EcpDart D)) := ecpNMap (ecpUMap G x) .X

section Y
variable {G : Hypermap D} {x : D} {m1 : D} {l : List D} (h : G.cpring x = m1 :: l)
include h

theorem ecpU_ring' : (ecpUMap G x).cpring .X = .Xe :: .X :: .icp m1 :: l.map EcpDart.icp := by
  rw [ecpU_ring, h]; rfl

theorem yM_ring : (yM G x).cpring .X = .icp .Xe :: .X :: (l.map EcpDart.icp).map EcpDart.icp :=
  ecpN_ring (ecpU_ring' h)

theorem yM_node_X : (yM G x).node (.icp .X) = .Xe := ecpN_node_b (ecpU_ring' h)

theorem yM_node_Xe : (yM G x).node .Xe = .icp (.icp m1) := ecpN_node_Xe (ecpU_ring' h)

theorem yM_node_m : (yM G x).node (.icp (.icp m1)) = .icp .X := ecpN_node_c (ecpU_ring' h)

end Y

theorem yM_off {G : Hypermap D} {x : D} {y : D} (hy : y ∉ G.cpring x) :
    (yM G x).node (.icp (.icp y)) = .icp (.icp (G.node y)) := node_ecpY_icp G x hy

/-- Swap the two pairs of new layers. -/
def swap22Fun (D : Type) : EcpDart (EcpDart (EcpDart (EcpDart D))) → EcpDart (EcpDart (EcpDart (EcpDart D)))
  | .X => .icp (.icp .X)
  | .Xe => .icp (.icp .Xe)
  | .icp .X => .icp (.icp (.icp .X))
  | .icp .Xe => .icp (.icp (.icp .Xe))
  | .icp (.icp .X) => .X
  | .icp (.icp .Xe) => .Xe
  | .icp (.icp (.icp .X)) => .icp .X
  | .icp (.icp (.icp .Xe)) => .icp .Xe
  | .icp (.icp (.icp (.icp y))) => .icp (.icp (.icp (.icp y)))

theorem swap22Fun_invol (D : Type) (u : EcpDart (EcpDart (EcpDart (EcpDart D)))) :
    swap22Fun D (swap22Fun D u) = u := by
  rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | y))) <;> rfl

def swap22 (D : Type) : EcpDart (EcpDart (EcpDart (EcpDart D))) ≃ EcpDart (EcpDart (EcpDart (EcpDart D))) :=
  ⟨swap22Fun D, swap22Fun D, swap22Fun_invol D, swap22Fun_invol D⟩

/-- Side A: `Y` at the base dart, three places on, `Y`. -/
noncomputable abbrev gA (G : Hypermap D) (x : D) := yM (yM G x) ((yM G x).ecpRPoint .X 3)
/-- Side B, first step: two places on, `Y`. -/
noncomputable abbrev gB1 (G : Hypermap D) (x : D) := yM G (G.ecpRPoint x 2)
/-- Side B: then `n` places on, `Y`. -/
noncomputable abbrev gB (G : Hypermap D) (x : D) (n : ℕ) := yM (gB1 G x) ((gB1 G x).ecpRPoint .X n)

section Far
variable {G : Hypermap D} {x : D} {m1 m2 m3 : D} {rest : List D} (h : G.cpring x = m1 :: m2 :: m3 :: rest)
include h

theorem rA2 : (yM G x).cpring ((yM G x).ecpRPoint .X 3) = .icp (.icp m3) ::
    ((rest.map EcpDart.icp).map EcpDart.icp ++ [.icp .Xe, .X, .icp (.icp m2)]) := by
  rw [cpring_ecpR, yM_ring h]; exact rot3 _ _ _ _

theorem rB1 : G.cpring (G.ecpRPoint x 2) = m3 :: (rest ++ [m1, m2]) := by
  rw [cpring_ecpR, h]; exact rot2 _ _ _

theorem rB3 : (gB1 G x).cpring ((gB1 G x).ecpRPoint .X (rest.length + 2)) = .icp (.icp m1) ::
    (.icp (.icp m2) :: .icp .Xe :: .X :: (rest.map EcpDart.icp).map EcpDart.icp) := by
  rw [cpring_ecpR, yM_ring (rB1 h)]
  have e1 : (.icp .Xe :: .X :: ((rest ++ [m1, m2]).map EcpDart.icp).map EcpDart.icp :
      List (EcpDart (EcpDart D))) =
      (.icp .Xe :: .X :: (rest.map EcpDart.icp).map EcpDart.icp) ++ [.icp (.icp m1), .icp (.icp m2)] := by
    simp
  rw [e1]; exact rot_app _ _ _ (by simp)

theorem far_ring : ((gA G x).cpring .X).map (swap22 D) =
    (gB G x (rest.length + 2)).cpring ((gB G x (rest.length + 2)).ecpRPoint .X 3) := by
  rw [cpring_ecpR, yM_ring (rA2 h), yM_ring (rB3 h)]
  simp only [List.map_cons]
  rw [rot3]
  simp [swap22, swap22Fun]

theorem far_off (u : EcpDart (EcpDart (EcpDart (EcpDart D)))) (hu : u ∉ (gA G x).cpring .X) :
    swap22Fun D ((gA G x).node u) = (gB G x (rest.length + 2)).node (swap22Fun D u) := by
  have hnd : (m1 :: m2 :: m3 :: rest).Nodup := h ▸ nodup_cpring
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨h12, h13, h1r⟩, ⟨h23, h2r⟩, h3r, hrn⟩ := hnd
  rw [yM_ring (rA2 h)] at hu
  rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | y)))
  · simp at hu
  · rw [yM_node_Xe (rA2 h)]
    show _ = (gB G x (rest.length + 2)).node (.icp (.icp .Xe))
    rw [yM_off (by rw [rB3 h]; simp), yM_node_Xe (rB1 h)]; rfl
  · rw [yM_node_X (rA2 h)]
    show _ = (gB G x (rest.length + 2)).node (.icp (.icp (.icp .X)))
    rw [yM_off (by rw [rB3 h]; simp), yM_node_X (rB1 h)]; rfl
  · simp at hu
  · simp at hu
  · rw [yM_off (by rw [rA2 h]; simp), yM_node_Xe h]
    show _ = (gB G x (rest.length + 2)).node .Xe
    rw [yM_node_Xe (rB3 h)]; rfl
  · rw [yM_off (by rw [rA2 h]; simp), yM_node_X h]
    show _ = (gB G x (rest.length + 2)).node (.icp .X)
    rw [yM_node_X (rB3 h)]; rfl
  · simp at hu
  · show _ = (gB G x (rest.length + 2)).node (.icp (.icp (.icp (.icp y))))
    by_cases hy1 : y = m1
    · subst hy1
      rw [yM_off (by rw [rA2 h]; simp [h12, h13, h1r]), yM_node_m h, yM_node_m (rB3 h)]; rfl
    · by_cases hy3 : y = m3
      · subst hy3
        rw [yM_node_m (rA2 h), yM_off (by rw [rB3 h]; simp [Ne.symm h13, Ne.symm h23, h3r]),
          yM_node_m (rB1 h)]; rfl
      · have hy2 : y ≠ m2 := by rintro rfl; simp at hu
        have hyr : y ∉ rest := by intro hr; simp [hr] at hu
        have hyG : y ∉ G.cpring x := by rw [h]; simp [hy1, hy2, hy3, hyr]
        have hyG' : y ∉ G.cpring (G.ecpRPoint x 2) := by
          rw [cpring_ecpR, List.mem_rotate]; exact hyG
        rw [yM_off (by rw [rA2 h]; simp [hy2, hy3, hyr]), yM_off hyG,
          yM_off (by rw [rB3 h]; simp [hy1, hy2, hyr]), yM_off hyG']; rfl

theorem far_edge (u : EcpDart (EcpDart (EcpDart (EcpDart D)))) :
    swap22Fun D ((gA G x).edge u) = (gB G x (rest.length + 2)).edge (swap22Fun D u) := by
  rcases u with _ | _ | (_ | _ | (_ | _ | (_ | _ | y))) <;> rfl

end Far

set_option maxHeartbeats 1600000 in
/-- **Two far-apart `Y` steps commute, on top of any pointed map with a ring of at least three darts.** -/
noncomputable def farYY (M : PointedMap) {m1 m2 m3 : M.Dart} {rest : List M.Dart}
    (h : M.cpring = m1 :: m2 :: m3 :: rest) :
    PIso ((M.ecpY.ecpR 3).ecpY) ((((M.ecpR 2).ecpY.ecpR (rest.length + 2)).ecpY).ecpR 3) := by
  haveI := M.finite
  letI := M.decEq
  have h' : M.map.cpring M.point = m1 :: m2 :: m3 :: rest := h
  refine PIso.ofRing (swap22 M.Dart) ?_ ?_ ?_
  · exact far_edge (G := M.map) (x := M.point) h'
  · exact far_ring (G := M.map) (x := M.point) h'
  · exact far_off (G := M.map) (x := M.point) h'

end FourColor


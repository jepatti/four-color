import FourColorGeometry.Shape.RingIso

/-! # What one step does, read off the ring list

A step only touches the ring. If the ring list (`cpring`) before the step is known, these lemmas give the ring
list after it, the `node` images of the darts that leave the ring, and say that every dart off the ring keeps
its `node` image and stays off the ring. With `PIso.ofRing` this turns "two step sequences give isomorphic maps
on top of any map" into a computation on lists.

* `U` step: `ecpU_ring`, `ecpU_off`, `ecpU_off_ring`.
* `N` step at a ring `a :: b :: c :: rest` (so the base dart is `b`): `ecpN_ring`, the new node
  `icp b ↦ Xe ↦ icp c ↦ icp b` (`ecpN_node_b`, `ecpN_node_Xe`, `ecpN_node_c`), `ecpN_off`, `ecpN_off_ring`.
* `R n` step: the port's `cpring_ecpR` (the map is unchanged). -/

namespace FourColor

open Hypermap

variable {D : Type} [Finite D] [DecidableEq D] (G : Hypermap D) (x₀ : D)

theorem ecpU_ring : (ecpUMap G x₀).cpring .X = .Xe :: .X :: (G.cpring x₀).map EcpDart.icp :=
  cpring_ecpU G x₀

theorem ecpU_off {y : D} (hy : y ∉ G.cpring x₀) :
    (ecpUMap G x₀).node (.icp y) = .icp (G.node y) := by
  have h : y ≠ G.node x₀ := fun e => hy (e ▸ node_mem_cpring)
  rw [ecpUMap_node]
  show (if y = G.node x₀ then (.X : EcpDart D) else .icp (G.node y)) = _
  rw [ite_eq_right h]

theorem ecpU_off_ring {y : D} (hy : y ∉ G.cpring x₀) :
    (.icp y : EcpDart D) ∉ (ecpUMap G x₀).cpring .X := by
  rw [ecpU_ring]
  simp [hy]

section N
variable {G x₀} {a b c : D} {rest : List D} (h : G.cpring x₀ = a :: b :: c :: rest)
include h

omit [DecidableEq D] in
theorem long_of_ring : G.LongCpring x₀ := by
  rw [long_cpring_iff, h]; simp

omit [DecidableEq D] in
theorem ring_abc : G.node x₀ = a ∧ x₀ = b ∧ G.node⁻¹ x₀ = c := by
  have h2 := head_long_cpring (long_of_ring h)
  rw [h, G.face_edge] at h2
  injection h2 with e1 h2
  injection h2 with e2 h2
  injection h2 with e3 _
  exact ⟨e1.symm, e2.symm, e3.symm⟩

theorem ecpN_ring : (ecpNMap G x₀).cpring .X = .icp a :: .X :: rest.map EcpDart.icp := by
  rw [cpring_ecpN_of_long G x₀ (long_of_ring h), (ring_abc h).1, h]
  rfl

theorem ecpN_node_b : (ecpNMap G x₀).node (.icp b) = .Xe := by
  rw [← (ring_abc h).2.1, ecpNMap_node]
  show (if x₀ = x₀ then (.Xe : EcpDart D) else _) = _
  rw [ite_eq_left rfl]

theorem ecpN_node_Xe : (ecpNMap G x₀).node .Xe = .icp c := by
  rw [← (ring_abc h).2.2, ecpNMap_node]
  rfl

theorem ecpN_node_c : (ecpNMap G x₀).node (.icp c) = .icp b := by
  obtain ⟨e1, e2, e3⟩ := ring_abc h
  have hnd : (a :: b :: c :: rest).Nodup := h ▸ nodup_cpring
  have hcb : c ≠ b := by
    intro e; subst e; simp at hnd
  have hab : a ≠ b := by
    intro e; subst e; simp at hnd
  have hnc : G.node c = b := by rw [← e3, ← e2]; simp
  rw [ecpNMap_node]
  show (if c = x₀ then (.Xe : EcpDart D) else if G.node (G.node c) = x₀ then .X else .icp (G.node c)) = _
  rw [ite_eq_right (by rw [e2]; exact hcb), hnc, ite_eq_right (by rw [← e2, e1, e2]; exact hab)]

omit h in
theorem ecpN_off {y : D} (hy : y ∉ G.cpring x₀) :
    (ecpNMap G x₀).node (.icp y) = .icp (G.node y) := by
  have h1 : y ≠ x₀ := fun e => hy (e ▸ self_mem_cpring)
  have h2 : G.node (G.node y) ≠ x₀ := fun e => hy (mem_cpring_of_node2 e)
  rw [ecpNMap_node]
  show (if y = x₀ then (.Xe : EcpDart D) else if G.node (G.node y) = x₀ then .X else .icp (G.node y)) = _
  rw [ite_eq_right h1, ite_eq_right h2]

theorem ecpN_off_ring {y : D} (hy : y ∉ rest) (hya : y ≠ a) :
    (.icp y : EcpDart D) ∉ (ecpNMap G x₀).cpring .X := by
  rw [ecpN_ring h]
  simp [hy, hya]

end N

end FourColor


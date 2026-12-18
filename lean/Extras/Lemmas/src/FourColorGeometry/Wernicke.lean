/-
Wernicke's theorem (1904) on the port's maps: a planar plain cubic connected map whose
faces all have at least five sides has a pentagon next to a pentagon or a hexagon.
(Dually: a planar triangulation of minimum degree 5 has a 5-5 or a 5-6 edge.)
Pure Euler + discharging via `exists_pos_gcharge`; no configuration data, no minimality.
-/
import FourColorGeometry.GenDischarge

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm

variable {D : Type*} (G : Hypermap D)

/-- Wernicke's rule: a pentagon gives 2 (of its 10) to each neighbor with 7 or more sides. -/
noncomputable def wernickeT (x : D) : ℤ :=
  if 7 ≤ G.arity x ∧ G.arity (G.edge x) = 5 then 2
  else if G.arity x = 5 ∧ 7 ≤ G.arity (G.edge x) then -2 else 0

variable {G}

theorem wernickeT_edge (hp : G.Plain) (x : D) : G.wernickeT (G.edge x) = - G.wernickeT x := by
  simp only [wernickeT, hp.edge_edge]
  split_ifs <;> omega

/-- In a plain cubic map `(face ∘ edge)³ = 1`. -/
theorem face_edge_cube (hc : G.Cubic) (w : D) :
    G.face (G.edge (G.face (G.edge (G.face (G.edge w))))) = w := by
  rw [← hc.node_node, ← hc.node_node, ← hc.node_node]
  rw [hc.node_node_node, hc.node_node_node]

variable [Finite D]

/-- The faces across two consecutive edges of a face are adjacent: if both are pentagons,
there is a pentagon-pentagon edge. -/
theorem adj_of_consecutive (hp : G.Plain) (hc : G.Cubic) (y : D) :
    ∃ z : D, G.arity z = G.arity (G.edge y) ∧ G.arity (G.edge z) = G.arity (G.edge (G.face y)) := by
  refine ⟨G.edge (G.face (G.edge (G.face y))), ?_, ?_⟩
  · have h := face_edge_cube hc (G.edge y)
    rw [hp.edge_edge] at h
    rw [← G.arity_face, h]
  · rw [hp.edge_edge, G.arity_face]

theorem orbit7 {x : D} (h7 : G.arity x = 7) :
    orbitList G.face x = [x, G.face x, G.face (G.face x), G.face (G.face (G.face x)),
      G.face (G.face (G.face (G.face x))), G.face (G.face (G.face (G.face (G.face x)))),
      G.face (G.face (G.face (G.face (G.face (G.face x)))))] := by
  have h : Function.minimalPeriod G.face x = 7 := h7
  simp [orbitList, h, List.range_succ, pow_succ, Perm.mul_apply]

/-- **Wernicke 1904.** -/
theorem wernicke (hG : G.PlanarPlainCubicConnected) (h5 : G.Pentagonal) :
    ∃ x : D, G.arity x = 5 ∧ (G.arity (G.edge x) = 5 ∨ G.arity (G.edge x) = 6) := by
  have hp := hG.base.base.plain
  have hc := hG.base.base.cubic
  by_contra H
  push Not at H
  obtain ⟨x, hx⟩ := G.exists_pos_gcharge hG G.wernickeT (wernickeT_edge hp)
  unfold gcharge at hx
  have hmem : ∀ y ∈ orbitList G.face x, G.arity y = G.arity x :=
    fun y hy => (G.arity_cface (mem_orbitList.mp hy)).symm
  have hlen : (orbitList G.face x).length = G.arity x := G.length_orbitList_face x
  have ha5 : 4 < G.arity x := h5 x
  have hup : ∀ y : D, G.wernickeT y ≤ 2 := by
    intro y; simp only [wernickeT]; split_ifs <;> omega
  rcases Nat.lt_or_ge (G.arity x) 7 with hlt | hge
  · -- arity 5 or 6: every dart of the face receives at most -2 (pentagon) or 0 (hexagon)
    rcases (show G.arity x = 5 ∨ G.arity x = 6 by omega) with h | h
    · have hall : ∀ y ∈ orbitList G.face x, G.wernickeT y ≤ -2 := by
        intro y hy
        have hy5 : G.arity y = 5 := (hmem y hy).trans h
        have := H y hy5
        have h4 : 4 < G.arity (G.edge y) := h5 _
        simp only [wernickeT]
        split_ifs <;> omega
      have := List.sum_le_length_nsmul ((orbitList G.face x).map G.wernickeT) (-2)
        (by intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; exact hall y hy)
      rw [List.length_map, hlen, nsmul_eq_mul, h] at this
      rw [h] at hx; push_cast at this hx; omega
    · have hall : ∀ y ∈ orbitList G.face x, G.wernickeT y ≤ 0 := by
        intro y hy
        have hy6 : G.arity y = 6 := (hmem y hy).trans h
        simp only [wernickeT]
        split_ifs <;> omega
      have := List.sum_le_length_nsmul ((orbitList G.face x).map G.wernickeT) 0
        (by intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; exact hall y hy)
      rw [List.length_map, hlen, nsmul_eq_mul, h] at this
      rw [h] at hx; push_cast at this hx; omega
  · rcases Nat.lt_or_ge (G.arity x) 8 with hlt8 | hge8
    · -- heptagon: no two consecutive neighbors are pentagons
      have h7 : G.arity x = 7 := by omega
      have hstep : ∀ y : D, G.arity y = 7 → G.wernickeT y ≤ 0 ∨ G.wernickeT (G.face y) ≤ 0 := by
        intro y hy
        by_contra hcon
        push Not at hcon
        have e1 : G.arity (G.edge y) = 5 := by
          by_contra hne
          have : G.wernickeT y ≤ 0 := by simp only [wernickeT]; split_ifs <;> omega
          omega
        have e2 : G.arity (G.edge (G.face y)) = 5 := by
          by_contra hne
          have hfy : G.arity (G.face y) = 7 := by rw [G.arity_face]; exact hy
          have : G.wernickeT (G.face y) ≤ 0 := by simp only [wernickeT]; split_ifs <;> omega
          omega
        obtain ⟨z, hz1, hz2⟩ := adj_of_consecutive hp hc y
        have := H z (hz1.trans e1)
        omega
      rw [orbit7 h7, h7] at hx
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hx
      have a0 := h7
      have a1 : G.arity (G.face x) = 7 := by rw [G.arity_face]; exact a0
      have a2 : G.arity (G.face (G.face x)) = 7 := by rw [G.arity_face]; exact a1
      have a3 : G.arity (G.face (G.face (G.face x))) = 7 := by rw [G.arity_face]; exact a2
      have a4 : G.arity (G.face (G.face (G.face (G.face x)))) = 7 := by
        rw [G.arity_face]; exact a3
      have a5 : G.arity (G.face (G.face (G.face (G.face (G.face x))))) = 7 := by
        rw [G.arity_face]; exact a4
      have s0 := hstep _ a0
      have s1 := hstep _ a1
      have s2 := hstep _ a2
      have s3 := hstep _ a3
      have s4 := hstep _ a4
      have s5 := hstep _ a5
      have u0 := hup x
      have u2 := hup (G.face (G.face x))
      have u4 := hup (G.face (G.face (G.face (G.face x))))
      have u6 := hup (G.face (G.face (G.face (G.face (G.face (G.face x))))))
      have u1 := hup (G.face x)
      have u3 := hup (G.face (G.face (G.face x)))
      have u5 := hup (G.face (G.face (G.face (G.face (G.face x)))))
      omega
    · have := List.sum_le_length_nsmul ((orbitList G.face x).map G.wernickeT) 2
        (by intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; exact hup y)
      rw [List.length_map, hlen, nsmul_eq_mul] at this
      push_cast at this; omega

end Hypermap
end FourColor

#print axioms FourColor.Hypermap.wernicke

/-
Franklin's theorem (1922) on the port's maps: a planar plain cubic connected map whose faces all
have at least five sides has a pentagon two of whose sides border faces with at most six sides.
(Dually: a planar triangulation of minimum degree 5 has a vertex of degree 5 with two neighbors
of degree 5 or 6.)  Rule: a pentagon gives 5/2 (of its 10) to each neighbor with 7+ sides.
-/
import FourColorGeometry.Wernicke

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm

variable {D : Type*} (G : Hypermap D)

/-- Franklin's rule at scale 2: a pentagon gives 5 (of its 20) to each 7+ neighbor. -/
noncomputable def franklinT (x : D) : ℤ :=
  if 7 ≤ G.arity x ∧ G.arity (G.edge x) = 5 then 5
  else if G.arity x = 5 ∧ 7 ≤ G.arity (G.edge x) then -5 else 0

variable {G}

theorem franklinT_edge (hp : G.Plain) (x : D) : G.franklinT (G.edge x) = - G.franklinT x := by
  simp only [franklinT, hp.edge_edge]
  split_ifs <;> omega

/-- `face (edge (face (edge (face y)))) = edge y` in a plain cubic map. -/
theorem face_efef (hp : G.Plain) (hc : G.Cubic) (y : D) :
    G.face (G.edge (G.face (G.edge (G.face y)))) = G.edge y := by
  have h := face_edge_cube hc (G.edge y)
  rwa [hp.edge_edge] at h

variable [Finite D]

theorem arity_efef (hp : G.Plain) (hc : G.Cubic) (y : D) :
    G.arity (G.edge (G.face (G.edge (G.face y)))) = G.arity (G.edge y) := by
  rw [← G.arity_face, face_efef hp hc]

theorem orbit5 {x : D} (h5 : G.arity x = 5) :
    orbitList G.face x = [x, G.face x, G.face (G.face x), G.face (G.face (G.face x)),
      G.face (G.face (G.face (G.face x)))] := by
  have h : Function.minimalPeriod G.face x = 5 := h5
  simp [orbitList, h, List.range_succ, pow_succ, Perm.mul_apply]

/-- **Franklin 1922.** Some pentagon has two different sides (`x` and its `k`-th successor)
across which the neighboring faces have at most six sides. -/
theorem franklin (hG : G.PlanarPlainCubicConnected) (hpent : G.Pentagonal) :
    ∃ (x : D) (k : ℕ), G.arity x = 5 ∧ 0 < k ∧ k < 5 ∧
      G.arity (G.edge x) ≤ 6 ∧ G.arity (G.edge (G.face^[k] x)) ≤ 6 := by
  have hp := hG.base.base.plain
  have hc := hG.base.base.cubic
  by_contra H
  push Not at H
  obtain ⟨x, hx⟩ := G.exists_pos_gcharge_scaled hG 2 (by norm_num) G.franklinT (franklinT_edge hp)
  have hlen : (orbitList G.face x).length = G.arity x := G.length_orbitList_face x
  have ha5 : 4 < G.arity x := hpent x
  have hup : ∀ y : D, G.franklinT y ≤ 5 := by
    intro y; simp only [franklinT]; split_ifs <;> omega
  -- a pentagon side whose neighbor has 7+ sides carries -5
  have hpair : ∀ a : D, G.arity a = 5 → ∀ k : ℕ, 0 < k → k < 5 →
      G.franklinT a ≤ -5 ∨ G.franklinT (G.face^[k] a) ≤ -5 := by
    intro a ha k hk0 hk5
    have hak : G.arity (G.face^[k] a) = 5 := by rw [G.arity_iterate_face]; exact ha
    by_contra hcon
    push Not at hcon
    have h1 : G.arity (G.edge a) ≤ 6 := by
      by_contra hne
      have : G.franklinT a ≤ -5 := by simp only [franklinT]; split_ifs <;> omega
      omega
    have h2 : G.arity (G.edge (G.face^[k] a)) ≤ 6 := by
      by_contra hne
      have : G.franklinT (G.face^[k] a) ≤ -5 := by simp only [franklinT]; split_ifs <;> omega
      omega
    have := H a k ha hk0 hk5 h1
    omega
  have hdown5 : ∀ y : D, G.arity y = 5 → G.franklinT y ≤ 0 := by
    intro y hy; simp only [franklinT]; split_ifs <;> omega
  rcases Nat.lt_or_ge (G.arity x) 7 with hlt | hge
  · rcases (show G.arity x = 5 ∨ G.arity x = 6 by omega) with h | h
    · rw [orbit5 h, h] at hx
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hx
      have a0 := h
      have a1 : G.arity (G.face x) = 5 := by rw [G.arity_face]; exact a0
      have a2 : G.arity (G.face (G.face x)) = 5 := by rw [G.arity_face]; exact a1
      have a3 : G.arity (G.face (G.face (G.face x))) = 5 := by rw [G.arity_face]; exact a2
      have a4 : G.arity (G.face (G.face (G.face (G.face x)))) = 5 := by
        rw [G.arity_face]; exact a3
      have d0 := hdown5 _ a0
      have d1 := hdown5 _ a1
      have d2 := hdown5 _ a2
      have d3 := hdown5 _ a3
      have d4 := hdown5 _ a4
      have p01 : G.franklinT x ≤ -5 ∨ G.franklinT (G.face x) ≤ -5 :=
        hpair x a0 1 (by omega) (by omega)
      have p02 : G.franklinT x ≤ -5 ∨ G.franklinT (G.face (G.face x)) ≤ -5 :=
        hpair x a0 2 (by omega) (by omega)
      have p03 : G.franklinT x ≤ -5 ∨ G.franklinT (G.face (G.face (G.face x))) ≤ -5 :=
        hpair x a0 3 (by omega) (by omega)
      have p04 : G.franklinT x ≤ -5 ∨ G.franklinT (G.face (G.face (G.face (G.face x)))) ≤ -5 :=
        hpair x a0 4 (by omega) (by omega)
      have p12 : G.franklinT (G.face x) ≤ -5 ∨ G.franklinT (G.face (G.face x)) ≤ -5 :=
        hpair _ a1 1 (by omega) (by omega)
      have p13 : G.franklinT (G.face x) ≤ -5 ∨ G.franklinT (G.face (G.face (G.face x))) ≤ -5 :=
        hpair _ a1 2 (by omega) (by omega)
      have p14 : G.franklinT (G.face x) ≤ -5
          ∨ G.franklinT (G.face (G.face (G.face (G.face x)))) ≤ -5 :=
        hpair _ a1 3 (by omega) (by omega)
      have p23 : G.franklinT (G.face (G.face x)) ≤ -5
          ∨ G.franklinT (G.face (G.face (G.face x))) ≤ -5 :=
        hpair _ a2 1 (by omega) (by omega)
      have p24 : G.franklinT (G.face (G.face x)) ≤ -5
          ∨ G.franklinT (G.face (G.face (G.face (G.face x)))) ≤ -5 :=
        hpair _ a2 2 (by omega) (by omega)
      have p34 : G.franklinT (G.face (G.face (G.face x))) ≤ -5
          ∨ G.franklinT (G.face (G.face (G.face (G.face x)))) ≤ -5 :=
        hpair _ a3 1 (by omega) (by omega)
      push_cast at hx
      omega
    · have hall : ∀ y ∈ orbitList G.face x, G.franklinT y ≤ 0 := by
        intro y hy
        have hy6 : G.arity y = 6 := ((G.arity_cface (mem_orbitList.mp hy)).symm).trans h
        simp only [franklinT]
        split_ifs <;> omega
      have := List.sum_le_length_nsmul ((orbitList G.face x).map G.franklinT) 0
        (by intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; exact hall y hy)
      rw [List.length_map, hlen, nsmul_eq_mul, h] at this
      rw [h] at hx; push_cast at this hx; omega
  · rcases Nat.lt_or_ge (G.arity x) 8 with hlt8 | hge8
    · -- heptagon: no three consecutive neighbors are pentagons
      have h7 : G.arity x = 7 := by omega
      have hstep : ∀ y : D, G.arity y = 7 →
          G.franklinT y ≤ 0 ∨ G.franklinT (G.face y) ≤ 0 ∨ G.franklinT (G.face (G.face y)) ≤ 0 := by
        intro y hy
        by_contra hcon
        push Not at hcon
        obtain ⟨c0, c1, c2⟩ := hcon
        have key : ∀ w : D, G.arity w = 7 → 0 < G.franklinT w → G.arity (G.edge w) = 5 := by
          intro w hw hpos
          by_contra hne
          have : G.franklinT w ≤ 0 := by simp only [franklinT]; split_ifs <;> omega
          omega
        have hy1 : G.arity (G.face y) = 7 := by rw [G.arity_face]; exact hy
        have hy2 : G.arity (G.face (G.face y)) = 7 := by rw [G.arity_face]; exact hy1
        have e0 := key y hy c0
        have e1 := key _ hy1 c1
        have e2 := key _ hy2 c2
        -- two sides of the middle pentagon
        set u2 := G.edge (G.face (G.edge (G.face (G.face y)))) with hu2
        have au2 : G.arity u2 = 5 := by rw [hu2, arity_efef hp hc]; exact e1
        have eu2 : G.arity (G.edge u2) = 5 := by
          rw [hu2, hp.edge_edge, G.arity_face]; exact e2
        have fu2 : G.face u2 = G.edge (G.face y) := face_efef hp hc (G.face y)
        have eu1 : G.arity (G.edge (G.face^[2] u2)) = 5 := by
          show G.arity (G.edge (G.face (G.face u2))) = 5
          rw [fu2, arity_efef hp hc]; exact e0
        have := H u2 2 au2 (by omega) (by omega) (by omega)
        omega
      have hx' := hx
      rw [orbit7 h7, h7] at hx'
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hx'
      have hper : G.face (G.face (G.face (G.face (G.face (G.face (G.face x)))))) = x := by
        have := G.iterate_face_arity x
        rw [h7] at this
        exact this
      have a0 := h7
      have a1 : G.arity (G.face x) = 7 := by rw [G.arity_face]; exact a0
      have a2 : G.arity (G.face (G.face x)) = 7 := by rw [G.arity_face]; exact a1
      have a3 : G.arity (G.face (G.face (G.face x))) = 7 := by rw [G.arity_face]; exact a2
      have a4 : G.arity (G.face (G.face (G.face (G.face x)))) = 7 := by
        rw [G.arity_face]; exact a3
      have a5 : G.arity (G.face (G.face (G.face (G.face (G.face x))))) = 7 := by
        rw [G.arity_face]; exact a4
      have a6 : G.arity (G.face (G.face (G.face (G.face (G.face (G.face x)))))) = 7 := by
        rw [G.arity_face]; exact a5
      have s0 := hstep _ a0
      have s1 := hstep _ a1
      have s2 := hstep _ a2
      have s3 := hstep _ a3
      have s4 := hstep _ a4
      have s5 := hstep _ a5
      have s6 := hstep _ a6
      rw [hper] at s5 s6
      have u0 := hup x
      have u1 := hup (G.face x)
      have u2 := hup (G.face (G.face x))
      have u3 := hup (G.face (G.face (G.face x)))
      have u4 := hup (G.face (G.face (G.face (G.face x))))
      have u5 := hup (G.face (G.face (G.face (G.face (G.face x)))))
      have u6 := hup (G.face (G.face (G.face (G.face (G.face (G.face x))))))
      push_cast at hx'
      omega
    · have := List.sum_le_length_nsmul ((orbitList G.face x).map G.franklinT) 5
        (by intro z hz; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz; exact hup y)
      rw [List.length_map, hlen, nsmul_eq_mul] at this
      push_cast at this; omega

end Hypermap
end FourColor

#print axioms FourColor.Hypermap.franklin

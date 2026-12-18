/-
A light triangle (classical, after Lebesgue 1940 and Kotzig): a planar plain cubic connected map
with all faces of at least five sides has a node whose three faces have at most 18 sides in total.
Dually: a planar triangulation of minimum degree 5 has a triangle of weight at most 18.
(Borodin 1989 sharpened 18 to 17; not attempted here.)
Rule, at scale 3: a pentagon gives 10 to each neighbor with 7 or more sides.
The three faces at the corner between sides `x` and `face x` of a face are that face and the
faces across `x` and across `face x` (pairwise adjacent: `adj_of_consecutive`).
-/
import FourColorGeometry.Franklin

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm

variable {D : Type*} (G : Hypermap D)

/-- Rule for the light triangle, scale 3: a pentagon gives 10 to each 7+ neighbor. -/
noncomputable def triT (x : D) : ℤ :=
  if 7 ≤ G.arity x ∧ G.arity (G.edge x) = 5 then 10
  else if G.arity x = 5 ∧ 7 ≤ G.arity (G.edge x) then -10 else 0

variable {G}

theorem triT_edge (hp : G.Plain) (x : D) : G.triT (G.edge x) = - G.triT x := by
  simp only [triT, hp.edge_edge]
  split_ifs <;> omega

variable [Finite D]

/-- The sum of a function over a face, written with iterates. -/
theorem sum_orbit_iter (x : D) (f : D → ℤ) :
    ((orbitList G.face x).map f).sum = ((List.range (G.arity x)).map fun i => f (G.face^[i] x)).sum := by
  simp only [orbitList, List.map_map]
  rfl

/-! Arithmetic cores, over abstract sequences (so `omega` sees plain atoms). -/

theorem tri_core5 (T : ℕ → ℤ) (B : ℕ → ℕ) (hw : B 5 = B 0)
    (hp : ∀ i, 5 + B i + B (i + 1) ≥ 19) (ht : ∀ i, T i ≤ 0 ∧ (7 ≤ B i → T i ≤ -10)) :
    ((List.range 5).map T).sum ≤ -30 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  have : 5 + B 0 + B 1 ≥ 19 := hp 0; have : 5 + B 1 + B 2 ≥ 19 := hp 1; have : 5 + B 2 + B 3 ≥ 19 := hp 2; have : 5 + B 3 + B 4 ≥ 19 := hp 3; have : 5 + B 4 + B 5 ≥ 19 := hp 4
  have := ht 0; have := ht 1; have := ht 2; have := ht 3; have := ht 4
  omega

theorem tri_core7 (T : ℕ → ℤ) (B : ℕ → ℕ) (hw : B 7 = B 0)
    (hp : ∀ i, 7 + B i + B (i + 1) ≥ 19) (ht : ∀ i, T i ≤ 10 ∧ (B i ≠ 5 → T i ≤ 0)) :
    ((List.range 7).map T).sum ≤ 30 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  have : 7 + B 0 + B 1 ≥ 19 := hp 0; have : 7 + B 1 + B 2 ≥ 19 := hp 1; have : 7 + B 2 + B 3 ≥ 19 := hp 2; have : 7 + B 3 + B 4 ≥ 19 := hp 3; have : 7 + B 4 + B 5 ≥ 19 := hp 4; have : 7 + B 5 + B 6 ≥ 19 := hp 5
  have : 7 + B 6 + B 7 ≥ 19 := hp 6
  have := ht 0; have := ht 1; have := ht 2; have := ht 3; have := ht 4; have := ht 5
  have := ht 6
  omega

theorem tri_core8 (T : ℕ → ℤ) (B : ℕ → ℕ)
    (hp : ∀ i, 8 + B i + B (i + 1) ≥ 19) (ht : ∀ i, T i ≤ 10 ∧ (B i ≠ 5 → T i ≤ 0)) :
    ((List.range 8).map T).sum ≤ 40 := by
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  have : 8 + B 0 + B 1 ≥ 19 := hp 0; have : 8 + B 2 + B 3 ≥ 19 := hp 2; have : 8 + B 4 + B 5 ≥ 19 := hp 4; have : 8 + B 6 + B 7 ≥ 19 := hp 6
  have := ht 0; have := ht 1; have := ht 2; have := ht 3; have := ht 4; have := ht 5
  have := ht 6; have := ht 7
  omega

theorem sum_range_le (T : ℕ → ℤ) (n : ℕ) (c : ℤ) (h : ∀ i, T i ≤ c) :
    ((List.range n).map T).sum ≤ n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    linarith [h n]

/-- **Light triangle.** -/
theorem light_triangle (hG : G.PlanarPlainCubicConnected) (hpent : G.Pentagonal) :
    ∃ x : D, G.arity x + G.arity (G.edge x) + G.arity (G.edge (G.face x)) ≤ 18 := by
  have hp := hG.base.base.plain
  by_contra H
  push Not at H
  obtain ⟨x, hx⟩ := G.exists_pos_gcharge_scaled hG 3 (by norm_num) G.triT (triT_edge hp)
  rw [sum_orbit_iter] at hx
  have hai : ∀ i, G.arity (G.face^[i] x) = G.arity x := fun i => G.arity_iterate_face i x
  let B : ℕ → ℕ := fun i => G.arity (G.edge (G.face^[i] x))
  let T : ℕ → ℤ := fun i => G.triT (G.face^[i] x)
  change 0 < 3 * (60 - 10 * (G.arity x : ℤ)) + ((List.range (G.arity x)).map T).sum at hx
  have hpair : ∀ i, G.arity x + B i + B (i + 1) ≥ 19 := by
    intro i
    have h := H (G.face^[i] x)
    rw [hai] at h
    show G.arity x + G.arity (G.edge (G.face^[i] x)) + G.arity (G.edge (G.face^[i + 1] x)) ≥ 19
    rw [Function.iterate_succ_apply']
    omega
  have hwrap : B (G.arity x) = B 0 := by
    show G.arity (G.edge (G.face^[G.arity x] x)) = G.arity (G.edge (G.face^[0] x))
    rw [G.iterate_face_arity, Function.iterate_zero, id]
  have hTi : ∀ i, T i = (if 7 ≤ G.arity x ∧ B i = 5 then 10
      else if G.arity x = 5 ∧ 7 ≤ B i then -10 else 0) := by
    intro i
    show G.triT (G.face^[i] x) = _
    simp only [triT, hai]
    rfl
  have ha5 : 4 < G.arity x := hpent x
  rcases (show G.arity x = 5 ∨ G.arity x = 6 ∨ G.arity x = 7 ∨ G.arity x = 8 ∨ 9 ≤ G.arity x
    by omega) with h | h | h | h | h
  · rw [h] at hx hwrap hpair
    have := tri_core5 T B hwrap hpair (fun i => by rw [hTi i, h]; constructor <;> [skip; intro _] <;>
      split_ifs <;> omega)
    push_cast at hx; omega
  · have := sum_range_le T (G.arity x) 0 (fun i => by rw [hTi i, h]; split_ifs <;> omega)
    rw [h] at this hx; push_cast at hx this; omega
  · rw [h] at hx hwrap hpair
    have := tri_core7 T B hwrap hpair (fun i => by rw [hTi i, h]; constructor <;> [skip; intro _] <;>
      split_ifs <;> omega)
    push_cast at hx; omega
  · rw [h] at hx hpair
    have := tri_core8 T B hpair (fun i => by rw [hTi i, h]; constructor <;> [skip; intro _] <;>
      split_ifs <;> omega)
    push_cast at hx; omega
  · have := sum_range_le T (G.arity x) 10 (fun i => by rw [hTi i]; split_ifs <;> omega)
    have h9 : (9 : ℤ) ≤ G.arity x := by exact_mod_cast h
    linarith

end Hypermap
end FourColor

#print axioms FourColor.Hypermap.light_triangle

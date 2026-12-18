import Heesch.Dis.RuleDef

/-!
# Canonical rotation of the root 5-face

The final charge `c5` of a 5-face dart is the average of `c4` over its face, so it is the same on
all five darts of the face.  Hence in an all-5/7 minimal counter-example some positive 5-dart has a
*canonical* neighbour pattern: among the five rotations of the list of arities of its edge
neighbours, its own list has the largest code.  The case tree may then discard any patch whose root
is visibly not canonical.
-/

namespace FourColor.WinnMayer.Heesch.Dis

open FourColor FourColor.Hypermap FourColor.WinnMayer.Heesch

/-- Code of an arity list: binary number with a 1 for every arity 5 (first entry most significant). -/
def codeL (l : List ℕ) : ℕ := l.foldl (fun a b => 2 * a + if b = 5 then 1 else 0) 0

section
variable {D : Type} [Finite D] {G : Hypermap D}

/-- Arities of the five edge neighbours around the face of `x`. -/
noncomputable def nbrs (G : Hypermap D) (x : D) : List ℕ :=
  (List.range 5).map fun k => G.arity (G.edge (G.face^[k] x))

theorem symm_f5 {x : D} (h5 : G.arity x = 5) {k : ℕ} (hk : k < 5) :
    (permWP G (List.replicate (k + 1) .f)).symm x = G.face^[4 - k] x := by
  rw [Equiv.symm_apply_eq, permWP_apply, permW_face, ← Function.iterate_add_apply]
  have : k + 1 + (4 - k) = G.arity x := by omega
  rw [this, G.iterate_face_arity]

theorem c5_five {x : D} (h5 : G.arity x = 5) :
    c5 G x = (c4 G x + c4 G (G.face^[1] x) + c4 G (G.face^[2] x) + c4 G (G.face^[3] x)
      + c4 G (G.face^[4] x)) / 5 := by
  have hs : ∀ k ∈ Finset.range 4, τF G (c4 G) k ((permWP G (List.replicate (k + 1) .f)).symm x)
      = c4 G (G.face^[4 - k] x) / 5 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [symm_f5 h5 (by omega)]
    simp only [τF, G.arity_iterate_face, h5, if_true]
  have ht : ∀ k ∈ Finset.range 4, τF G (c4 G) k x = c4 G x / 5 := by
    intro k _; simp only [τF, h5, if_true]
  simp only [c5, stage]
  rw [Finset.sum_congr rfl ht, Finset.sum_congr rfl hs]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  ring

theorem c5_face {x : D} (h5 : G.arity x = 5) : c5 G (G.face x) = c5 G x := by
  have h5' : G.arity (G.face x) = 5 := by rw [G.arity_face]; exact h5
  rw [c5_five h5', c5_five h5]
  have e : ∀ k, G.face^[k] (G.face x) = G.face^[k + 1] x := fun k =>
    (Function.iterate_succ_apply _ _ _).symm
  have h55 : G.face^[5] x = x := by rw [← h5]; exact G.iterate_face_arity x
  rw [e, e, e, e, h55]
  simp only [Function.iterate_zero, id, zero_add, Function.iterate_one]
  ring

theorem c5_iter {x : D} (h5 : G.arity x = 5) (j : ℕ) : c5 G (G.face^[j] x) = c5 G x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', c5_face (by rw [G.arity_iterate_face]; exact h5), ih]

theorem nbrs_length (x : D) : (nbrs G x).length = 5 := by simp [nbrs]

theorem nbrs_iter {x : D} (h5 : G.arity x = 5) (j : ℕ) :
    nbrs G (G.face^[j] x) = (nbrs G x).rotate j := by
  apply List.ext_getElem
  · simp [nbrs]
  · intro i h1 h2
    rw [List.getElem_rotate]
    simp only [nbrs, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    congr 2
    rw [← Function.iterate_add_apply]
    have hp : Function.minimalPeriod G.face x = 5 := h5
    rw [← hp, Function.iterate_mod_minimalPeriod_eq]

/-- **Canonical positive 5-dart.** -/
theorem exists_five_pos_canon {D : Type} [Finite D] {G : Hypermap D}
    (hmin : G.MinimalCounterExample) (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7) :
    ∃ x, G.arity x = 5 ∧ 0 < c5 G x ∧ ∀ j < 5, codeL ((nbrs G x).rotate j) ≤ codeL (nbrs G x) := by
  obtain ⟨x0, h5, hpos⟩ := exists_five_pos hmin h57
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range 5)
    (fun j => codeL ((nbrs G x0).rotate j)) ⟨0, by simp⟩
  refine ⟨G.face^[j] x0, by rw [G.arity_iterate_face]; exact h5, by rw [c5_iter h5]; exact hpos, ?_⟩
  intro i hi
  rw [nbrs_iter h5, List.rotate_rotate]
  have hm : (nbrs G x0).rotate (j + i) = (nbrs G x0).rotate ((j + i) % 5) := by
    rw [← nbrs_length (G := G) x0, List.rotate_mod]
  rw [hm]
  exact hmax _ (Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))

end

end FourColor.WinnMayer.Heesch.Dis

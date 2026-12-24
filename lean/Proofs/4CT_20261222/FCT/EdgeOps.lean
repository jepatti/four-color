module

public import FCT.Restrict

@[expose] public section

/-!
# Deleting and contracting an edge

For a plain map (every edge has two darts `x`, `e x`):

* `deleteEdge`: remove the edge; the two faces on its sides merge. Needs the two sides to be
  different faces (the edge is not a bridge).
* `contractEdge`: shrink the edge to a point; its two end nodes merge. Needs the two ends to
  be different nodes (the edge is not a loop).

Both are built from steps (`FCT.MapStep`) that leave the two darts isolated, then the
isolated darts are dropped (`FCT.Restrict`). The Euler defect never grows, so planar maps
stay planar: `planar_deleteEdge`, `planar_contractEdge`.

Isolating one dart `x` with `e x = x` is the step `(n (x w), (x w) f)` with `w = n⁻¹ x`:
it skips `x` in its node and in its face (`isoNF`).
-/

namespace FCT

open Equiv Function Relation

universe u

namespace Map

variable {D : Type u} [DecidableEq D] (M : Map D)

/-- Isolate the dart `x` (assumed fixed by `e`): skip it in its node and its face. -/
def isoNF (x : D) : Map D :=
  if M.n x = x then M else M.stepNF x (M.n⁻¹ x)

theorem isoNF_e (x : D) : (M.isoNF x).e = M.e := by
  unfold isoNF; split_ifs <;> rfl

theorem f_eq_inv_n_of_e {x : D} (hx : M.e x = x) : M.f x = M.n⁻¹ x := by
  apply M.n.injective
  have h0 : M.n (M.n⁻¹ x) = x := by simp
  rw [h0]
  have := M.nfe x
  rwa [hx] at this

variable [Finite D]

theorem defect_isoNF_le {x : D} (hx : M.e x = x) : (M.isoNF x).defect ≤ M.defect := by
  unfold isoNF
  split_ifs with h
  · exact le_rfl
  · apply defect_stepNF_le
    · intro e; apply h; conv_lhs => rw [e]
      simp
    · exact ⟨-1, by simp⟩
    · rw [← M.f_eq_inv_n_of_e hx]
      exact (Perm.SameCycle.refl _ _).apply_right

end Map

namespace Map

variable {D : Type u} [DecidableEq D] (M : Map D)

/-- The map with the edge `x, e x` contracted, both darts still present but isolated. -/
def contractIso (x : D) : Map D :=
  ((M.stepEN x (M.e x)).isoNF x).isoNF (M.e x)

omit [DecidableEq D] in
theorem invariant_of_iso {M' : Map D} (P : D → Prop)
    (hiso : ∀ z, ¬ P z → M'.e z = z ∧ M'.n z = z ∧ M'.f z = z) : M'.Invariant P := by
  have key : ∀ p : Perm D, (∀ z, ¬ P z → p z = z) → ∀ z, P (p z) ↔ P z := by
    intro p hp z
    constructor
    · intro h; by_contra hz; rw [hp z hz] at h; exact hz h
    · intro h; by_contra hz
      have := hp _ hz
      exact (by rw [p.injective this] at hz; exact hz h)
  exact ⟨key _ fun z hz => (hiso z hz).1, key _ fun z hz => (hiso z hz).2.1,
    key _ fun z hz => (hiso z hz).2.2⟩

variable [Finite D]

end Map

end FCT

import FCT.Restrict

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

Ours; nothing here comes from the Lean port.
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

theorem isoNF_fixed {x : D} (hx : M.e x = x) :
    (M.isoNF x).e x = x ∧ (M.isoNF x).n x = x ∧ (M.isoNF x).f x = x := by
  unfold isoNF
  split_ifs with h
  · refine ⟨hx, h, ?_⟩
    rw [M.f_eq_inv_n_of_e hx]
    conv_lhs => rw [← h]
    simp
  · refine ⟨hx, ?_, ?_⟩
    · show M.n (swap x (M.n⁻¹ x) x) = x
      simp
    · show swap x (M.n⁻¹ x) (M.f x) = x
      rw [M.f_eq_inv_n_of_e hx, swap_apply_right]

/-- Isolated darts other than `x` stay isolated. -/
theorem isoNF_keeps {x z : D} (hzx : z ≠ x)
    (hz : M.e z = z ∧ M.n z = z ∧ M.f z = z) :
    (M.isoNF x).e z = z ∧ (M.isoNF x).n z = z ∧ (M.isoNF x).f z = z := by
  unfold isoNF
  split_ifs with h
  · exact hz
  · have hzw : z ≠ M.n⁻¹ x := by
      intro e; apply hzx
      have := congrArg M.n e
      rw [hz.2.1] at this; simpa using this
    refine ⟨hz.1, ?_, ?_⟩
    · show M.n (swap x (M.n⁻¹ x) z) = z
      rw [swap_apply_of_ne_of_ne hzx hzw, hz.2.1]
    · show swap x (M.n⁻¹ x) (M.f z) = z
      rw [hz.2.2, swap_apply_of_ne_of_ne hzx hzw]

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

/-- A map is **plain** in the sense of `Map.Plain`. Shorthand used below. -/
abbrev IsPlain {D : Type u} (M : Map D) : Prop := M.Plain

namespace Map

variable {D : Type u} [DecidableEq D] (M : Map D)

/-- After the first step, both darts of the edge `x, e x` are fixed by `e`. -/
theorem stepFE_e_fixed (hp : M.Plain) (x : D) :
    (M.stepFE x (M.e x)).e x = x ∧ (M.stepFE x (M.e x)).e (M.e x) = M.e x := by
  constructor
  · show swap x (M.e x) (M.e x) = x; simp
  · show swap x (M.e x) (M.e (M.e x)) = M.e x
    rw [(hp x).1, swap_apply_left]

theorem stepEN_e_fixed (hp : M.Plain) (x : D) :
    (M.stepEN x (M.e x)).e x = x ∧ (M.stepEN x (M.e x)).e (M.e x) = M.e x := by
  constructor
  · show M.e (swap x (M.e x) x) = x
    rw [swap_apply_left, (hp x).1]
  · show M.e (swap x (M.e x) (M.e x)) = M.e x
    rw [swap_apply_right]

/-- The map with the edge `x, e x` removed, both darts still present but isolated. -/
def deleteIso (x : D) : Map D :=
  ((M.stepFE x (M.e x)).isoNF x).isoNF (M.e x)

/-- The map with the edge `x, e x` contracted, both darts still present but isolated. -/
def contractIso (x : D) : Map D :=
  ((M.stepEN x (M.e x)).isoNF x).isoNF (M.e x)

/-- The two darts of the edge. -/
def NotEdge (x z : D) : Prop := z ≠ x ∧ z ≠ M.e x

instance (x : D) : DecidablePred (M.NotEdge x) := fun _ => instDecidableAnd

theorem iso_both {M1 : Map D} (hp : M.Plain) (x : D) (h1 : M1.e x = x)
    (h2 : M1.e (M.e x) = M.e x) :
    ∀ z, ¬ M.NotEdge x z →
      ((M1.isoNF x).isoNF (M.e x)).e z = z ∧ ((M1.isoNF x).isoNF (M.e x)).n z = z ∧
        ((M1.isoNF x).isoNF (M.e x)).f z = z := by
  intro z hz
  have hxy : M.e x ≠ x := (hp x).2
  have hy : (M1.isoNF x).e (M.e x) = M.e x := by rw [isoNF_e]; exact h2
  by_cases hzx : z = x
  · subst hzx
    apply (M1.isoNF z).isoNF_keeps (Ne.symm hxy)
    exact M1.isoNF_fixed h1
  · have : z = M.e x := by
      unfold NotEdge at hz; push Not at hz; exact hz hzx
    subst this
    exact (M1.isoNF x).isoNF_fixed hy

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

theorem deleteIso_iso (hp : M.Plain) (x : D) :
    ∀ z, ¬ M.NotEdge x z →
      (M.deleteIso x).e z = z ∧ (M.deleteIso x).n z = z ∧ (M.deleteIso x).f z = z :=
  M.iso_both hp x (M.stepFE_e_fixed hp x).1 (M.stepFE_e_fixed hp x).2

theorem contractIso_iso (hp : M.Plain) (x : D) :
    ∀ z, ¬ M.NotEdge x z →
      (M.contractIso x).e z = z ∧ (M.contractIso x).n z = z ∧ (M.contractIso x).f z = z :=
  M.iso_both hp x (M.stepEN_e_fixed hp x).1 (M.stepEN_e_fixed hp x).2

/-- **Delete the edge** `x, e x` (on the darts other than `x`, `e x`). -/
def deleteEdge (hp : M.Plain) (x : D) : Map {z // M.NotEdge x z} :=
  (M.deleteIso x).restrict (invariant_of_iso _ (M.deleteIso_iso hp x))

/-- **Contract the edge** `x, e x` (on the darts other than `x`, `e x`). -/
def contractEdge (hp : M.Plain) (x : D) : Map {z // M.NotEdge x z} :=
  (M.contractIso x).restrict (invariant_of_iso _ (M.contractIso_iso hp x))

variable [Finite D]

/-- Deleting any edge never increases the defect (bridge or not). -/
theorem defect_deleteEdge_le (hp : M.Plain) (x : D) :
    (M.deleteEdge hp x).defect ≤ M.defect := by
  have hxy : x ≠ M.e x := (hp x).2.symm
  have hsc : M.e.SameCycle x (M.e x) := (Perm.SameCycle.refl _ _).apply_right
  -- step 1: if the two sides are different faces they merge (same defect), otherwise the
  -- face splits (defect does not grow)
  have s1 : (M.stepFE x (M.e x)).defect ≤ M.defect := by
    by_cases hb : M.f.SameCycle x (M.e x)
    · exact defect_stepFE_le M x (M.e x) hxy hb hsc
    apply le_of_eq
    apply defect_stepFE_eq_of_merge_split M x (M.e x) hb hsc hxy
    apply conn_of_sameCycle_f
    exact sameCycle_swapR_of_not M.f x (M.e x) hb
  have s2 := (M.stepFE x (M.e x)).defect_isoNF_le (M.stepFE_e_fixed hp x).1
  have s3 := ((M.stepFE x (M.e x)).isoNF x).defect_isoNF_le (x := M.e x)
    (by rw [isoNF_e]; exact (M.stepFE_e_fixed hp x).2)
  have s4 := (M.deleteIso x).defect_drop_isolated
    (invariant_of_iso _ (M.deleteIso_iso hp x)) (M.deleteIso_iso hp x)
  have s3' : (M.deleteIso x).defect ≤ ((M.stepFE x (M.e x)).isoNF x).defect := s3
  unfold deleteEdge
  rw [s4]
  omega

/-- Contracting any edge never increases the defect (loop or not). -/
theorem defect_contractEdge_le (hp : M.Plain) (x : D) :
    (M.contractEdge hp x).defect ≤ M.defect := by
  have hxy : x ≠ M.e x := (hp x).2.symm
  have hsc : M.e.SameCycle x (M.e x) := (Perm.SameCycle.refl _ _).apply_right
  have s1 : (M.stepEN x (M.e x)).defect ≤ M.defect := by
    by_cases hl : M.n.SameCycle x (M.e x)
    · exact defect_stepEN_le M x (M.e x) hxy hsc hl
    apply le_of_eq
    apply defect_stepEN_eq_of_split_merge M x (M.e x) hsc hl hxy
    apply conn_of_sameCycle_n
    -- the nodes of `x` and `e x` have merged
    show (swap x (M.e x) * M.n).SameCycle x (M.e x)
    rw [swap_mul_eq_mul_swap]
    set p := M.n⁻¹ x
    set q := M.n⁻¹ (M.e x)
    have hpq : ¬ M.n.SameCycle p q := by
      intro h; apply hl
      have := (Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 h))
      simpa [p, q] using this
    have h := sameCycle_swapR_of_not M.n p q hpq
    have h2 := Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 h)
    have ep : (M.n * swap p q) p = M.e x := by simp [p, q]
    have eq : (M.n * swap p q) q = x := by simp [p, q]
    unfold swapR at h2
    rw [ep, eq] at h2
    exact h2.symm
  have s2 := (M.stepEN x (M.e x)).defect_isoNF_le (M.stepEN_e_fixed hp x).1
  have s3 := ((M.stepEN x (M.e x)).isoNF x).defect_isoNF_le (x := M.e x)
    (by rw [isoNF_e]; exact (M.stepEN_e_fixed hp x).2)
  have s4 := (M.contractIso x).defect_drop_isolated
    (invariant_of_iso _ (M.contractIso_iso hp x)) (M.contractIso_iso hp x)
  have s3' : (M.contractIso x).defect ≤ ((M.stepEN x (M.e x)).isoNF x).defect := s3
  unfold contractEdge
  rw [s4]
  omega

theorem planar_deleteEdge (hp : M.Plain) (x : D) (hM : M.Planar) :
    (M.deleteEdge hp x).Planar := by
  rw [planar_iff_defect] at hM ⊢
  have := M.defect_deleteEdge_le hp x
  omega

theorem planar_contractEdge (hp : M.Plain) (x : D) (hM : M.Planar) :
    (M.contractEdge hp x).Planar := by
  rw [planar_iff_defect] at hM ⊢
  have := M.defect_contractEdge_le hp x
  omega

/-- **Bridge lemma.** In a planar plain map, if both sides of the edge `x, e x` are the same
face, then cutting the edge (`stepFE`) disconnects `x` from `e x`. This is the only form of the
Jordan curve theorem the proof needs. -/
theorem bridge_disconnects (hp : M.Plain) (hM : M.Planar) (x : D)
    (hb : M.f.SameCycle x (M.e x)) : ¬ (M.stepFE x (M.e x)).Conn x (M.e x) := by
  intro hc
  have hxy : x ≠ M.e x := (hp x).2.symm
  have hsc : M.e.SameCycle x (M.e x) := (Perm.SameCycle.refl _ _).apply_right
  have c := step_counts x (M.e x) M.f M.e M.n
    (by rw [linkRel_rot]; exact M.conn_of_sameCycle_e hsc)
  have hc' : EqvGen (linkRel (M.f * swap x (M.e x)) (swap x (M.e x) * M.e) M.n) x (M.e x) := by
    have : linkRel (M.f * swap x (M.e x)) (swap x (M.e x) * M.e) M.n =
        (M.stepFE x (M.e x)).Link := by
      rw [linkRel_rot]; rfl
    rw [this]; exact hc
  have c3 := c.2.2 hc'
  rw [ncomp_rot M.f M.e M.n, ncomp_rot (M.f * swap x (M.e x))] at c3
  have h1 := ncyc_swapR_split M.f x (M.e x) hxy hb
  have h2 := ncyc_swapL_split M.e x (M.e x) hxy hsc
  unfold swapR at h1
  have h3 := (M.stepFE x (M.e x)).euler_le
  have h4 : orbits M.e + orbits M.n + orbits M.f = Nat.card D + 2 * M.components := hM.symm
  change ncyc (swap x (M.e x) * M.e) + ncyc M.n + ncyc (M.f * swap x (M.e x)) ≤
    Nat.card D + 2 * ncomp (swap x (M.e x) * M.e) M.n (M.f * swap x (M.e x)) at h3
  change ncyc M.e + ncyc M.n + ncyc M.f = Nat.card D + 2 * ncomp M.e M.n M.f at h4
  omega

end Map

end FCT

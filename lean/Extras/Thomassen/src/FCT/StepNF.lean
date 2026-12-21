import FCT.MapStep

/-!
# Exact bookkeeping for one `stepNF`

`stepNF a b` multiplies `n` on the right and `f` on the left by `(a b)`. Its effect on node,
face and component counts, for every merge/split pattern, and the resulting defect change.
Ours; nothing here comes from the Lean port.
-/

namespace FCT

open Equiv Function Relation

universe u

namespace Map

set_option linter.unusedSectionVars false

variable {D : Type u} [Finite D] [DecidableEq D] (M : Map D) (a b : D)

theorem defect_add : M.defect + (orbits M.e + orbits M.n + orbits M.f) =
    Nat.card D + 2 * M.components := by
  have := M.euler_le; unfold defect; omega

theorem stepNF_e : (M.stepNF a b).e = M.e := rfl
theorem stepNF_n : (M.stepNF a b).n = M.n * swap a b := rfl
theorem stepNF_f : (M.stepNF a b).f = swap a b * M.f := rfl

theorem stepNF_stepNF : (M.stepNF a b).stepNF a b = M := by
  cases M; simp [stepNF, mul_assoc, Equiv.swap_mul_self_mul]

theorem conn_iff_link (N : Map D) (x y : D) : N.Conn x y ↔ EqvGen (linkRel N.n N.f N.e) x y := by
  unfold Conn Link; rw [show (fun x y => y = N.e x ∨ y = N.n x ∨ y = N.f x) = linkRel N.e N.n N.f
    from rfl, linkRel_rot]

/-- Components when `a, b` are connected before and after. -/
theorem comp_stepNF_eq (h1 : M.Conn a b) (h2 : (M.stepNF a b).Conn a b) :
    (M.stepNF a b).components = M.components := by
  have c := step_counts a b M.n M.f M.e ((conn_iff_link M a b).1 h1)
  have c3 := c.2.2 ((conn_iff_link _ a b).1 h2)
  rw [components_eq, components_eq, ncomp_rot M.e, ncomp_rot (M.stepNF a b).e]
  exact c3

/-- Components when `a, b` are connected before. -/
theorem comp_stepNF_le (h1 : M.Conn a b) :
    M.components ≤ (M.stepNF a b).components ∧
    (M.stepNF a b).components ≤ M.components + 1 := by
  have c := step_counts a b M.n M.f M.e ((conn_iff_link M a b).1 h1)
  rw [components_eq, components_eq, ncomp_rot M.e, ncomp_rot (M.stepNF a b).e]
  exact ⟨c.1, c.2.1⟩

/-- Joining two components. -/
theorem comp_stepNF_join (h : ¬ M.Conn a b) :
    (M.stepNF a b).components + 1 = M.components := by
  have hn : ¬ M.n.SameCycle a b := fun h' => h (M.conn_of_sameCycle_n h')
  have h2 : (M.stepNF a b).Conn a b :=
    (M.stepNF a b).conn_of_sameCycle_n (sameCycle_swapR_of_not M.n a b hn)
  set N := M.stepNF a b
  have e1 : linkSetoid N.n N.f N.e = joinSetoid (linkSetoid (N.n * swap a b) (swap a b * N.f) N.e) a b := by
    ext x y; exact link_iff_join N.n N.f N.e a b ((conn_iff_link N a b).1 h2) x y
  have hNN : N.stepNF a b = M := stepNF_stepNF M a b
  have e2 : linkSetoid (N.n * swap a b) (swap a b * N.f) N.e = linkSetoid M.n M.f M.e := by
    rw [← hNN]; rfl
  rw [e2] at e1
  have hnot : ¬ (linkSetoid M.n M.f M.e) a b := fun h' => h ((conn_iff_link M a b).2 h')
  have := card_joinSetoid (linkSetoid M.n M.f M.e) a b hnot
  rw [components_eq, components_eq, ncomp_rot M.e, ncomp_rot N.e]
  unfold ncomp; rw [e1]; exact this

/-- `n` merge (different nodes) and `f` merge (different faces), different components:
the defect is unchanged. -/
theorem defect_stepNF_mm_join (hn : ¬ M.n.SameCycle a b) (hf : ¬ M.f.SameCycle a b)
    (hc : ¬ M.Conn a b) : (M.stepNF a b).defect = M.defect := by
  have h1 := ncyc_swapR_merge M.n a b hn
  have h2 := ncyc_swapL_merge M.f a b hf
  have hcc := comp_stepNF_join M a b hc
  have d1 := M.defect_add; have d2 := (M.stepNF a b).defect_add
  rw [stepNF_e, stepNF_n, stepNF_f] at d2
  simp only [orbits_eq] at d1 d2
  unfold swapR at h1
  omega

/-- `n` merge, `f` split: defect unchanged. -/
theorem defect_stepNF_ms (hab : a ≠ b) (hn : ¬ M.n.SameCycle a b) (hf : M.f.SameCycle a b) :
    (M.stepNF a b).defect = M.defect := by
  have h1 := ncyc_swapR_merge M.n a b hn
  have h2 := ncyc_swapL_split M.f a b hab hf
  have hc1 : M.Conn a b := M.conn_of_sameCycle_f hf
  have hc2 : (M.stepNF a b).Conn a b :=
    (M.stepNF a b).conn_of_sameCycle_n (sameCycle_swapR_of_not M.n a b hn)
  have hcc := comp_stepNF_eq M a b hc1 hc2
  have d1 := M.defect_add; have d2 := (M.stepNF a b).defect_add
  rw [stepNF_e, stepNF_n, stepNF_f] at d2
  simp only [orbits_eq] at d1 d2
  unfold swapR at h1
  omega

/-- `n` merge, `f` merge, same component: defect grows by two. -/
theorem defect_stepNF_mm_conn (hn : ¬ M.n.SameCycle a b) (hf : ¬ M.f.SameCycle a b)
    (hc : M.Conn a b) : (M.stepNF a b).defect = M.defect + 2 := by
  have h1 := ncyc_swapR_merge M.n a b hn
  have h2 := ncyc_swapL_merge M.f a b hf
  have hc2 : (M.stepNF a b).Conn a b :=
    (M.stepNF a b).conn_of_sameCycle_n (sameCycle_swapR_of_not M.n a b hn)
  have hcc := comp_stepNF_eq M a b hc hc2
  have d1 := M.defect_add; have d2 := (M.stepNF a b).defect_add
  rw [stepNF_e, stepNF_n, stepNF_f] at d2
  simp only [orbits_eq] at d1 d2
  unfold swapR at h1
  omega

/-- `n` split, `f` split, still connected: defect drops by two. -/
theorem defect_stepNF_ss (hab : a ≠ b) (hn : M.n.SameCycle a b) (hf : M.f.SameCycle a b)
    (hc : (M.stepNF a b).Conn a b) : (M.stepNF a b).defect + 2 = M.defect := by
  have h1 := ncyc_swapR_split M.n a b hab hn
  have h2 := ncyc_swapL_split M.f a b hab hf
  have hcc := comp_stepNF_eq M a b (M.conn_of_sameCycle_f hf) hc
  have d1 := M.defect_add; have d2 := (M.stepNF a b).defect_add
  rw [stepNF_e, stepNF_n, stepNF_f] at d2
  simp only [orbits_eq] at d1 d2
  unfold swapR at h1
  omega

end Map

end FCT

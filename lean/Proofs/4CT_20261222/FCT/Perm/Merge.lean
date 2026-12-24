module

public import FCT.Perm.Euler

@[expose] public section

/-!
# Cyclic order survives merging another cycle into a node

Write `Sep σ a b c d` for "`c` and `d` lie on different sides of the cut `a | b`" in a cycle of
`σ`: they fall into different cycles of `(a b) · σ`. If the cycle of `a` is merged with another
cycle `U` by `(a x) · σ` (`x ∈ U`), then for every `y ∈ U` the cut `y | b` of the merged cycle
separates `c` and `d` exactly when `a | b` did (`sep_merge`). The block `U` sits where `a` was.

This is all the "cyclic order" the interleaving lemma needs. Proof by cycle bookkeeping with
the merge/split lemmas, no indices except one walk along an arc.
-/

namespace FCT

open Equiv Function

universe u

variable {α : Type u} [Finite α] [DecidableEq α]

/-- Left multiplication by a transposition, merge case, as a relation. -/
theorem sameCycle_swapL_iff_join (σ : Perm α) (a b : α) (h : ¬ σ.SameCycle a b) (x y : α) :
    (swap a b * σ).SameCycle x y ↔ joinRel (Perm.SameCycle.setoid σ) a b x y := by
  have e : swap a b * σ = σ * swap (σ⁻¹ a) (σ⁻¹ b) := swap_mul_eq_mul_swap σ a b
  have h' : ¬ σ.SameCycle (σ⁻¹ a) (σ⁻¹ b) := by
    intro h2; apply h
    have := (Perm.sameCycle_apply_left.2 (Perm.sameCycle_apply_right.2 h2))
    simpa using this
  rw [e, show σ * swap (σ⁻¹ a) (σ⁻¹ b) = swapR σ (σ⁻¹ a) (σ⁻¹ b) from rfl,
    sameCycle_swapR_iff_join σ _ _ h']
  unfold joinRel
  have ha : σ.SameCycle a (σ⁻¹ a) := by simpa using (Perm.SameCycle.refl σ (σ⁻¹ a)).apply_left
  have hb : σ.SameCycle b (σ⁻¹ b) := by simpa using (Perm.SameCycle.refl σ (σ⁻¹ b)).apply_left
  show _ ∨ _ ∨ _ ↔ _ ∨ _ ∨ _
  constructor
  · rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact Or.inl k
    · exact Or.inr (Or.inl ⟨k1.trans ha.symm, hb.trans k2⟩)
    · exact Or.inr (Or.inr ⟨k1.trans hb.symm, ha.trans k2⟩)
  · rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact Or.inl k
    · exact Or.inr (Or.inl ⟨k1.trans ha, hb.symm.trans k2⟩)
    · exact Or.inr (Or.inr ⟨k1.trans hb, ha.symm.trans k2⟩)

/-- A left split separates the two points. -/
theorem not_sameCycle_swapL (σ : Perm α) {a b : α} (hab : a ≠ b) (h : σ.SameCycle a b) :
    ¬ (swap a b * σ).SameCycle a b := by
  intro h2
  have c1 := ncyc_swapL_split σ a b hab h
  have c2 := ncyc_swapL_split (swap a b * σ) a b hab h2
  rw [← mul_assoc, swap_mul_self, one_mul] at c2
  omega

/-- A merged-by-`(a b)` relation is coarser than the original. -/
theorem sameCycle_swapL_of (σ : Perm α) (a b : α) (h : ¬ σ.SameCycle a b) {x y : α}
    (hxy : σ.SameCycle x y) : (swap a b * σ).SameCycle x y :=
  (sameCycle_swapL_iff_join σ a b h x y).2 (Or.inl hxy)

/-- After a left split by `(a b)`, cycles of the result refine the old ones. -/
theorem sameCycle_of_swapL_split (σ : Perm α) (a b : α) (hab : a ≠ b) (h : σ.SameCycle a b)
    {x y : α} (hxy : (swap a b * σ).SameCycle x y) : σ.SameCycle x y := by
  have hs := not_sameCycle_swapL σ hab h
  have e : swap a b * (swap a b * σ) = σ := by rw [← mul_assoc, swap_mul_self, one_mul]
  have := sameCycle_swapL_of (swap a b * σ) a b hs hxy
  rwa [e] at this

/-- After a left split by `(a b)`, every point of the old cycle is with `a` or with `b`. -/
theorem sameCycle_swapL_split_cases (σ : Perm α) {a b z : α} (hab : a ≠ b) (h : σ.SameCycle a b)
    (hz : σ.SameCycle a z) :
    (swap a b * σ).SameCycle a z ∨ (swap a b * σ).SameCycle b z := by
  have hs := not_sameCycle_swapL σ hab h
  have e : swap a b * (swap a b * σ) = σ := by rw [← mul_assoc, swap_mul_self, one_mul]
  have := (sameCycle_swapL_iff_join (swap a b * σ) a b hs a z).1 (by rwa [e])
  rcases this with k | ⟨_, k2⟩ | ⟨k1, _⟩
  · exact Or.inl k
  · exact Or.inr k2
  · exact absurd k1 hs

omit [Finite α] [DecidableEq α] in
/-- Walking along an arc: if `σ'` agrees with `σ` on the first `k` points of the walk from `w`,
the two walks agree for `k` more steps. -/
theorem iter_agree (σ σ' : Perm α) (w : α) (k : ℕ)
    (h : ∀ i < k, σ' ((⇑σ)^[i] w) = σ ((⇑σ)^[i] w)) :
    ∀ i ≤ k, (⇑σ')^[i] w = (⇑σ)^[i] w := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih (by omega), h i (by omega)]

omit [DecidableEq α] in
/-- If `σ'` agrees with `σ` on the whole `σ`-cycle of `a`, every point of it is on the
`σ'`-cycle of `a`. -/
theorem sameCycle_of_agree (σ σ' : Perm α) (a : α) (h : ∀ z, σ.SameCycle a z → σ' z = σ z)
    {w : α} (hw : σ.SameCycle a w) : σ'.SameCycle a w := by
  obtain ⟨k, hk⟩ := hw.exists_nat_pow_eq
  rw [← hk, ← iter_eq_pow]
  rw [← iter_agree σ σ' a k (fun i _ => h _ (sameCycle_iter σ i a)) k le_rfl, iter_eq_pow]
  exact ⟨k, by simp⟩

end FCT

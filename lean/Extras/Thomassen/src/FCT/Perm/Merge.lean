import FCT.Perm.Euler

/-!
# Cyclic order survives merging another cycle into a node

Write `Sep σ a b c d` for "`c` and `d` lie on different sides of the cut `a | b`" in a cycle of
`σ`: they fall into different cycles of `(a b) · σ`. If the cycle of `a` is merged with another
cycle `U` by `(a x) · σ` (`x ∈ U`), then for every `y ∈ U` the cut `y | b` of the merged cycle
separates `c` and `d` exactly when `a | b` did (`sep_merge`). The block `U` sits where `a` was.

This is all the "cyclic order" the interleaving lemma needs. Proof by cycle bookkeeping with
the merge/split lemmas, no indices except one walk along an arc.

Ours; nothing here comes from the Lean port.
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

omit [Finite α] in
/-- The product of transpositions behind `sep_merge`. -/
theorem swap_identity {a b x y : α} (hab : a ≠ b) (hax : a ≠ x) (hay : a ≠ y) (hbx : b ≠ x)
    (hby : b ≠ y) (hxy : x ≠ y) :
    swap y b * swap a x = swap a y * swap y b * swap b x * swap a b := by
  ext z
  simp only [Perm.mul_apply, swap_apply_def]
  split_ifs <;> simp_all

/-- The core case of `sep_merge`: `c` on the `a` side and `d` on the `b` side. -/
theorem sep_merge_aux (σ : Perm α) {a b c d x y : α}
    (hab : a ≠ b) (hb : σ.SameCycle a b) (hx : ¬ σ.SameCycle a x) (hy : σ.SameCycle x y)
    (hyx : y ≠ x)
    (hc' : (swap a b * σ).SameCycle a c) (hd' : (swap a b * σ).SameCycle b d) :
    ¬ (swap y b * (swap a x * σ)).SameCycle c d := by
  set m := swap a b * σ with hm
  have hs : ¬ m.SameCycle a b := not_sameCycle_swapL σ hab hb
  have hsub : ∀ {u v}, m.SameCycle u v → σ.SameCycle u v :=
    fun h => sameCycle_of_swapL_split σ a b hab hb h
  -- where `x` and `y` are
  have hax : a ≠ x := fun e => hx (e ▸ Perm.SameCycle.refl σ a)
  have hbx' : ¬ σ.SameCycle b x := fun h => hx (hb.trans h)
  have hbx : b ≠ x := fun e => hbx' (e ▸ Perm.SameCycle.refl σ b)
  have hay' : ¬ σ.SameCycle a y := fun h => hx (h.trans hy.symm)
  have hay : a ≠ y := fun e => hay' (e ▸ Perm.SameCycle.refl σ a)
  have hby' : ¬ σ.SameCycle b y := fun h => hay' (hb.trans h)
  have hby : b ≠ y := fun e => hby' (e ▸ Perm.SameCycle.refl σ b)
  have hxy : x ≠ y := hyx.symm
  have em : swap a b * m = σ := by rw [hm, ← mul_assoc, swap_mul_self, one_mul]
  have hjoin : ∀ u v, σ.SameCycle u v ↔ joinRel (Perm.SameCycle.setoid m) a b u v := by
    intro u v; rw [← sameCycle_swapL_iff_join m a b hs u v, em]
  have hmxy : m.SameCycle x y := by
    rcases (hjoin x y).1 hy with k | ⟨k1, _⟩ | ⟨k1, _⟩
    · exact k
    · exact absurd (hsub k1).symm hx
    · exact absurd (hsub k1).symm hbx'
  have hmbx : ¬ m.SameCycle b x := fun h => hbx' (hsub h)
  -- `Ca`, the `m`-cycle of `a`, avoids `b`, `x`, `y`
  have nCa_b : ¬ m.SameCycle a b := hs
  have nCa_x : ¬ m.SameCycle a x := fun h => hx (hsub h)
  have nCa_y : ¬ m.SameCycle a y := fun h => hay' (hsub h)
  -- `G1 = (b x) m` merges `Cb` and `U`; `F' = (y b) G1` splits again
  set G1 := swap b x * m with hG1
  have hG1yb : G1.SameCycle y b := by
    have := (sameCycle_swapL_iff_join m b x hmbx y b).2 (Or.inr (Or.inr ⟨hmxy.symm, Perm.SameCycle.refl m b⟩))
    exact this
  set F' := swap y b * G1 with hF'
  have hF'yb : ¬ F'.SameCycle y b := not_sameCycle_swapL G1 hby.symm hG1yb
  have hF'_apply : ∀ z, F' z = swap y b (swap b x (m z)) := fun z => rfl
  -- on `Ca`, `F'` is `m`
  have agreeA : ∀ z, m.SameCycle a z → F' z = m z := by
    intro z hz
    have hmz : m.SameCycle a (m z) := hz.apply_right
    have h1 : m z ≠ b := fun e => nCa_b (e ▸ hmz)
    have h2 : m z ≠ x := fun e => nCa_x (e ▸ hmz)
    have h3 : m z ≠ y := fun e => nCa_y (e ▸ hmz)
    rw [hF'_apply, swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne h3 h1]
  have hF'ac : F'.SameCycle a c := sameCycle_of_agree m F' a agreeA hc'
  -- the `F'`-cycle of `a` stays inside `Ca`
  have closeA : ∀ {w}, F'.SameCycle a w → m.SameCycle a w := by
    intro w hw
    have R : Equivalence (fun u v : α => m.SameCycle a u ↔ m.SameCycle a v) :=
      ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
    have := sameCycle_rec F' R (fun z => by
      by_cases hz : m.SameCycle a z
      · rw [agreeA z hz]; exact ⟨fun _ => hz.apply_right, fun _ => hz⟩
      · constructor
        · intro h; exact absurd h hz
        · intro h
          exfalso
          have hmz : ¬ m.SameCycle a (m z) := fun h' => hz (Perm.sameCycle_apply_right.1 h')
          rw [hF'_apply] at h
          by_cases e1 : m z = b
          · rw [e1, swap_apply_left, swap_apply_of_ne_of_ne hxy hbx.symm] at h; exact nCa_x h
          by_cases e2 : m z = x
          · rw [e2, swap_apply_right, swap_apply_right] at h; exact nCa_y h
          rw [swap_apply_of_ne_of_ne e1 e2] at h
          by_cases e3 : m z = y
          · rw [e3, swap_apply_left] at h; exact nCa_b h
          rw [swap_apply_of_ne_of_ne e3 e1] at h; exact hmz h) hw
    exact this.1 (Perm.SameCycle.refl m a)
  -- on `Cb`, `F'` walks like `m` from `b` until just before returning to `b`
  have hp := periodic_pos m b
  set p := minimalPeriod m b with hpdef
  have walkB : ∀ i ≤ p - 1, (⇑F')^[i] b = (⇑m)^[i] b := by
    apply iter_agree
    intro i hi
    have hz : m.SameCycle b ((⇑m)^[i + 1] b) := sameCycle_iter m (i + 1) b
    have h1 : (⇑m)^[i + 1] b ≠ b := iter_ne_of_lt m (by omega) (by omega)
    have h2 : (⇑m)^[i + 1] b ≠ x := fun e => hmbx (e ▸ hz)
    have h3 : (⇑m)^[i + 1] b ≠ y := fun e =>
      hby' (by have := hsub (e ▸ hz); exact this)
    rw [hF'_apply, ← iterate_succ_apply' (f := ⇑m), swap_apply_of_ne_of_ne h1 h2,
      swap_apply_of_ne_of_ne h3 h1]
  have hF'bd : F'.SameCycle b d := by
    obtain ⟨j, hj⟩ := hd'.exists_nat_pow_eq
    have hjd : (⇑m)^[j % p] b = d := by
      rw [iterate_mod_minimalPeriod_eq, iter_eq_pow, hj]
    have hjp : j % p ≤ p - 1 := by have := Nat.mod_lt j hp; omega
    rw [← hjd, ← walkB _ hjp]
    exact sameCycle_iter F' _ b
  have hF'bx : F'.SameCycle b x := by
    have hz0 := walkB (p - 1) le_rfl
    have hlast : m ((⇑m)^[p - 1] b) = b := by
      rw [← iterate_succ_apply' (f := ⇑m), Nat.succ_eq_add_one, Nat.sub_add_cancel hp]
      exact iter_period m b
    have : F' ((⇑m)^[p - 1] b) = x := by
      rw [hF'_apply, hlast, swap_apply_left, swap_apply_of_ne_of_ne hxy hbx.symm]
    rw [← this, ← hz0]
    exact (sameCycle_iter F' _ b).apply_right
  -- now merge `a` and `y`
  have hF'ay : ¬ F'.SameCycle a y := fun h => nCa_y (closeA h)
  have eF : swap y b * (swap a x * σ) = swap a y * F' := by
    rw [hF', hG1, hm]
    rw [show swap a y * (swap y b * (swap b x * (swap a b * σ))) =
      (swap a y * swap y b * swap b x * swap a b) * σ by simp only [mul_assoc]]
    rw [← swap_identity hab hax hay hbx hby hxy, mul_assoc]
  rw [eF, sameCycle_swapL_iff_join F' a y hF'ay]
  rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
  · exact hs ((closeA (hF'ac.trans k)).trans hd'.symm)
  · exact hF'yb (k2.trans hF'bd.symm)
  · exact hs ((closeA k2).trans hd'.symm)

/-- **Merging a cycle into the cut keeps the separation.** -/
theorem sep_merge (σ : Perm α) {a b c d x y : α}
    (hab : a ≠ b) (hb : σ.SameCycle a b) (hx : ¬ σ.SameCycle a x) (hy : σ.SameCycle x y)
    (hyx : y ≠ x) (hc : σ.SameCycle a c) (hd : σ.SameCycle a d)
    (hsep : ¬ (swap a b * σ).SameCycle c d) :
    ¬ (swap y b * (swap a x * σ)).SameCycle c d := by
  rcases sameCycle_swapL_split_cases σ hab hb hc with hc' | hc' <;>
  rcases sameCycle_swapL_split_cases σ hab hb hd with hd' | hd'
  · exact absurd (hc'.symm.trans hd') hsep
  · exact sep_merge_aux σ hab hb hx hy hyx hc' hd'
  · exact fun h => sep_merge_aux σ hab hb hx hy hyx hd' hc' h.symm
  · exact absurd (hc'.symm.trans hd') hsep

end FCT

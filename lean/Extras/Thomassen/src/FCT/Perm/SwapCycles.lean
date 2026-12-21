import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Cycle counts under one transposition

`ncyc p` counts the cycles of a permutation of a finite type, fixed points included.
Composing with a transposition `swap a b` (on the right) changes the count by exactly one:
it merges the cycles of `a` and `b` when they differ, and splits their common cycle when
they agree. This is the one counting fact behind every Euler-count argument in `FCT`.

Our own proof (walks along cycles by iterates); nothing here comes from the Lean port.
-/

namespace FCT

open Equiv Function

universe u

variable {α : Type u}

/-- The number of cycles of `p`, fixed points included. -/
noncomputable def ncyc (p : Perm α) : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid p))

section Join

/-! ### Adding one pair to an equivalence relation lowers the class count by one -/

variable (s : Setoid α) (a b : α)

/-- The equivalence relation `s` with `a` and `b` joined. -/
def joinRel (x y : α) : Prop := s x y ∨ (s x a ∧ s b y) ∨ (s x b ∧ s a y)

theorem joinRel_equiv : Equivalence (joinRel s a b) where
  refl x := Or.inl (s.refl x)
  symm := by
    rintro x y (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (s.symm h)
    · exact Or.inr (Or.inr ⟨s.symm h2, s.symm h1⟩)
    · exact Or.inr (Or.inl ⟨s.symm h2, s.symm h1⟩)
  trans := by
    rintro x y z (h | ⟨h1, h2⟩ | ⟨h1, h2⟩) (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact Or.inl (s.trans h k)
    · exact Or.inr (Or.inl ⟨s.trans h k1, k2⟩)
    · exact Or.inr (Or.inr ⟨s.trans h k1, k2⟩)
    · exact Or.inr (Or.inl ⟨h1, s.trans h2 k⟩)
    · exact Or.inr (Or.inl ⟨h1, k2⟩)
    · exact Or.inl (s.trans h1 k2)
    · exact Or.inr (Or.inr ⟨h1, s.trans h2 k⟩)
    · exact Or.inl (s.trans h1 k2)
    · exact Or.inr (Or.inr ⟨h1, k2⟩)

/-- The joined setoid. -/
def joinSetoid : Setoid α := ⟨joinRel s a b, joinRel_equiv s a b⟩

theorem card_joinSetoid [Finite α] (hab : ¬ s a b) :
    Nat.card (Quotient (joinSetoid s a b)) + 1 = Nat.card (Quotient s) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  -- `g` sends an `s`-class to its joined class
  let g : Quotient s → Quotient (joinSetoid s a b) :=
    Quotient.map' id (fun x y h => Or.inl h)
  let T : Finset (Quotient s) := Finset.univ.erase (Quotient.mk s b)
  have hinj : Set.InjOn g T := by
    intro p hp q hq hpq
    induction p using Quotient.inductionOn with | h x => ?_
    induction q using Quotient.inductionOn with | h y => ?_
    have hx : ¬ s x b := fun h => (Finset.mem_erase.1 hp).1 (Quotient.sound h)
    have hy : ¬ s y b := fun h => (Finset.mem_erase.1 hq).1 (Quotient.sound h)
    have : joinRel s a b x y := Quotient.exact hpq
    apply Quotient.sound
    rcases this with h | ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h
    · exact absurd (s.symm h2) hy
    · exact absurd h1 hx
  have himg : T.image g = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro r
    induction r using Quotient.inductionOn with | h x => ?_
    by_cases hx : s x b
    · refine Finset.mem_image.2 ⟨Quotient.mk s a, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · exact fun h => hab (Quotient.exact h)
      · apply Quotient.sound
        exact Or.inr (Or.inl ⟨s.refl a, s.symm hx⟩)
    · exact Finset.mem_image.2 ⟨Quotient.mk s x,
        Finset.mem_erase.2 ⟨fun h => hx (Quotient.exact h), Finset.mem_univ _⟩, rfl⟩
  have h1 : T.card = Fintype.card (Quotient (joinSetoid s a b)) := by
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_univ]
  have h2 : T.card + 1 = Fintype.card (Quotient s) := by
    simp [T, Finset.card_erase_of_mem]
    have : 0 < Fintype.card (Quotient s) := Fintype.card_pos_iff.2 ⟨Quotient.mk s b⟩
    omega
  omega

end Join

section Walk

variable (σ : Perm α)

/-- Iterates of a permutation as a function. -/
theorem iter_eq_pow (n : ℕ) (x : α) : (⇑σ)^[n] x = (σ ^ n) x := by
  rw [Perm.coe_pow]

theorem sameCycle_iter (n : ℕ) (x : α) : σ.SameCycle x ((⇑σ)^[n] x) := by
  rw [iter_eq_pow]; exact ⟨n, by simp⟩

/-- A relation closed under one step of `σ` holds along every cycle (finite type). -/
theorem sameCycle_rec [Finite α] {R : α → α → Prop} (hR : Equivalence R)
    (hstep : ∀ x, R x (σ x)) {x y : α} (h : σ.SameCycle x y) : R x y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn]; clear hn h
  induction n with
  | zero => exact hR.refl x
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hR.trans ih (hstep _)

theorem periodic_pos [Finite α] (x : α) : 0 < minimalPeriod σ x := by
  apply minimalPeriod_pos_of_mem_periodicPts
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine ⟨orderOf σ, hpos, ?_⟩
  show (⇑σ)^[orderOf σ] x = x
  rw [iter_eq_pow, pow_orderOf_eq_one]; rfl

theorem iter_period (x : α) : (⇑σ)^[minimalPeriod σ x] x = x := iterate_minimalPeriod

theorem iter_ne_of_lt [Finite α] {x : α} {i : ℕ} (h0 : 0 < i) (hi : i < minimalPeriod σ x) :
    (⇑σ)^[i] x ≠ x := by
  intro h
  have := iterate_injOn_Iio_minimalPeriod (f := σ) (x := x)
    (show i ∈ Set.Iio (minimalPeriod σ x) from hi)
    (show 0 ∈ Set.Iio (minimalPeriod σ x) from periodic_pos σ x) (by simpa using h)
  omega

end Walk

section Swap

variable [Finite α] [DecidableEq α] (σ : Perm α) (a b : α)

/-- The permutation `σ` followed after `swap a b`: `x ↦ σ (swap a b x)`. -/
abbrev swapR : Perm α := σ * swap a b

omit [Finite α] in
theorem swapR_apply_of_ne {x : α} (ha : x ≠ a) (hb : x ≠ b) : swapR σ a b x = σ x := by
  simp [swapR, Perm.mul_apply, swap_apply_of_ne_of_ne ha hb]

/-- If `a` and `b` lie on different cycles of `σ`, then they lie on one cycle of `σ · (a b)`. -/
theorem sameCycle_swapR_of_not (h : ¬ σ.SameCycle a b) : (swapR σ a b).SameCycle a b := by
  have hab : a ≠ b := fun e => h (e ▸ Perm.SameCycle.refl σ a)
  set m := minimalPeriod σ b
  have hm := periodic_pos σ b
  -- `(σ (a b))^[i] a = σ^[i] b` for `1 ≤ i ≤ m`
  have key : ∀ i, 1 ≤ i → i ≤ m → (⇑(swapR σ a b))^[i] a = (⇑σ)^[i] b := by
    intro i h1 h2
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [swapR]
      · rw [iterate_succ_apply', ih hi (by omega), iterate_succ_apply']
        apply swapR_apply_of_ne
        · intro e
          exact h (Perm.SameCycle.symm (e ▸ sameCycle_iter σ i b))
        · exact iter_ne_of_lt σ hi (by omega)
  have := key m hm le_rfl
  rw [iter_period] at this
  exact ⟨(m : ℤ), by rw [zpow_natCast, ← iter_eq_pow, this]⟩

/-- Merging: different cycles of `σ` give the joined relation for `σ · (a b)`. -/
theorem sameCycle_swapR_iff_join (h : ¬ σ.SameCycle a b) (x y : α) :
    (swapR σ a b).SameCycle x y ↔ joinRel (Perm.SameCycle.setoid σ) a b x y := by
  have hab : a ≠ b := fun e => h (e ▸ Perm.SameCycle.refl σ a)
  have hJ := joinRel_equiv (Perm.SameCycle.setoid σ) a b
  have hS : Equivalence (swapR σ a b).SameCycle :=
    (Perm.SameCycle.setoid (swapR σ a b)).iseqv
  have hab' := sameCycle_swapR_of_not σ a b h
  constructor
  · intro hxy
    apply sameCycle_rec (swapR σ a b) hJ _ hxy
    intro z
    by_cases ha : z = a
    · subst ha
      simp only [swapR, Perm.mul_apply, swap_apply_left]
      exact Or.inr (Or.inl ⟨Perm.SameCycle.refl σ z, (Perm.SameCycle.refl σ b).apply_right⟩)
    by_cases hb : z = b
    · subst hb
      simp only [swapR, Perm.mul_apply, swap_apply_right]
      exact Or.inr (Or.inr ⟨Perm.SameCycle.refl σ z, (Perm.SameCycle.refl σ a).apply_right⟩)
    rw [swapR_apply_of_ne σ a b ha hb]
    exact Or.inl (Perm.SameCycle.refl σ z).apply_right
  · -- every `σ`-step is a `σ (a b)`-same-cycle pair
    have hstep : ∀ z, (swapR σ a b).SameCycle z (σ z) := by
      intro z
      by_cases ha : z = a
      · subst ha
        have : σ z = swapR σ z b b := by simp [swapR, Perm.mul_apply]
        rw [this]; exact hab'.trans (Perm.SameCycle.refl _ b).apply_right
      by_cases hb : z = b
      · subst hb
        have : σ z = swapR σ a z a := by simp [swapR, Perm.mul_apply]
        rw [this]; exact hab'.symm.trans (Perm.SameCycle.refl _ a).apply_right
      rw [← swapR_apply_of_ne σ a b ha hb]
      exact (Perm.SameCycle.refl _ z).apply_right
    have hsub : ∀ u v, σ.SameCycle u v → (swapR σ a b).SameCycle u v :=
      fun u v huv => sameCycle_rec σ hS hstep huv
    rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact hsub _ _ k
    · exact (hsub _ _ k1).trans (hab'.trans (hsub _ _ k2))
    · exact (hsub _ _ k1).trans (hab'.symm.trans (hsub _ _ k2))

/-- **Merge**: if `a`, `b` lie on different cycles, `σ · (a b)` has one cycle fewer. -/
theorem ncyc_swapR_merge (h : ¬ σ.SameCycle a b) : ncyc (swapR σ a b) + 1 = ncyc σ := by
  have e : Perm.SameCycle.setoid (swapR σ a b) = joinSetoid (Perm.SameCycle.setoid σ) a b := by
    ext x y
    exact sameCycle_swapR_iff_join σ a b h x y
  unfold ncyc
  rw [e]
  exact card_joinSetoid _ a b h

/-- If `a ≠ b` lie on one cycle of `σ`, they lie on different cycles of `σ · (a b)`. -/
theorem not_sameCycle_swapR_of (hab : a ≠ b) (h : σ.SameCycle a b) :
    ¬ (swapR σ a b).SameCycle a b := by
  set k := minimalPeriod σ a
  have hk := periodic_pos σ a
  -- write `b = σ^[j] a` with `0 < j < k`
  obtain ⟨j, hj⟩ : ∃ j, j < k ∧ (⇑σ)^[j] a = b := by
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    refine ⟨n % k, Nat.mod_lt _ hk, ?_⟩
    rw [iterate_mod_minimalPeriod_eq, iter_eq_pow, hn]
  obtain ⟨hjk, hjb⟩ := hj
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact absurd hjb.symm (by simpa using hab.symm)
    · exact h0
  have inj : ∀ p q, p < k → q < k → (⇑σ)^[p] a = (⇑σ)^[q] a → p = q := fun p q hp hq e =>
    iterate_injOn_Iio_minimalPeriod (f := σ) (x := a)
      (show p ∈ Set.Iio k from hp) (show q ∈ Set.Iio k from hq) e
  -- the closed set `{a} ∪ {σ^[i] a | j < i < k}`
  let P : α → Prop := fun y => y = a ∨ ∃ i, j < i ∧ i < k ∧ y = (⇑σ)^[i] a
  have hstep : ∀ y, P y → P (swapR σ a b y) := by
    rintro y (rfl | ⟨i, hi1, hi2, rfl⟩)
    · have : swapR σ y b y = (⇑σ)^[j + 1] y := by
        simp [swapR, Perm.mul_apply, ← hjb, iterate_succ_apply']
      rw [this]
      by_cases hjk1 : j + 1 = k
      · left; rw [hjk1]; exact iter_period σ y
      · right; exact ⟨j + 1, by omega, by omega, rfl⟩
    · have hne_a : (⇑σ)^[i] a ≠ a := iter_ne_of_lt σ (by omega) hi2
      have hne_b : (⇑σ)^[i] a ≠ b := by
        rw [← hjb]; intro e; have := inj i j hi2 hjk e; omega
      have e2 : σ ((⇑σ)^[i] a) = (⇑σ)^[i + 1] a := (iterate_succ_apply' _ _ _).symm
      rw [swapR_apply_of_ne σ a b hne_a hne_b, e2]
      by_cases hik : i + 1 = k
      · left; rw [hik]; exact iter_period σ a
      · right; exact ⟨i + 1, by omega, by omega, rfl⟩
  have hPb : ¬ P b := by
    rintro (e | ⟨i, hi1, hi2, e⟩)
    · exact hab e.symm
    · rw [← hjb] at e; have := inj j i hjk hi2 e; omega
  intro hsc
  obtain ⟨n, hn⟩ := hsc.exists_nat_pow_eq
  apply hPb
  rw [← hn]
  clear hn
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih => rw [pow_succ', Perm.mul_apply]; exact hstep _ ih

/-- **Split**: if `a ≠ b` lie on one cycle, `σ · (a b)` has one cycle more. -/
theorem ncyc_swapR_split (hab : a ≠ b) (h : σ.SameCycle a b) :
    ncyc (swapR σ a b) = ncyc σ + 1 := by
  have h' := not_sameCycle_swapR_of σ a b hab h
  have := ncyc_swapR_merge (swapR σ a b) a b h'
  have e : swapR (swapR σ a b) a b = σ := by simp [swapR, mul_assoc]
  rw [e] at this
  omega

end Swap

end FCT

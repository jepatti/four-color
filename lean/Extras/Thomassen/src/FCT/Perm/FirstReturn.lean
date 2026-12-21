import FCT.Perm.SwapCycles

/-!
# First return of a permutation to a set

For a permutation `σ` of a finite type and a set `P`, `frPerm σ P` sends a point `x ∈ P` to the
first point of `P` after `x` on its `σ`-cycle, and fixes the points outside `P`. This is how
faces shrink when darts are removed from a map ("faces just lose darts").

* `isFR_frPerm`, `frPerm_eq`: the defining property, and uniqueness.
* `sameCycle_of_frPerm`: cycles of the first return lie inside cycles of `σ`.
* `frPerm_skip`: removing one more point `x₀` is the transposition update
  `skip1 τ x₀ = (x₀ (τ x₀)) · τ`, which is what isolating one dart does to a face.

Ours; nothing here comes from the Lean port.
-/

namespace FCT

open Equiv Function

universe u

variable {α : Type u} [Finite α] (σ : Perm α) (P : α → Prop)

/-- `y` is the first point of `P` after `x` along `σ`. -/
def IsFR (x y : α) : Prop :=
  ∃ j, 0 < j ∧ y = (⇑σ)^[j] x ∧ P y ∧ ∀ i, 0 < i → i < j → ¬ P ((⇑σ)^[i] x)

omit [Finite α] in
theorem isFR_unique {x y y' : α} (h : IsFR σ P x y) (h' : IsFR σ P x y') : y = y' := by
  obtain ⟨j, hj, rfl, hP, hI⟩ := h
  obtain ⟨j', hj', rfl, hP', hI'⟩ := h'
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · exact absurd hP (hI' j hj hlt)
  · rfl
  · exact absurd hP' (hI j' hj' hgt)

theorem exists_isFR {x : α} (hx : P x) : ∃ y, IsFR σ P x y := by
  classical
  have ex : ∃ j, 0 < j ∧ P ((⇑σ)^[j] x) :=
    ⟨minimalPeriod σ x, periodic_pos σ x, by rw [iter_period]; exact hx⟩
  refine ⟨_, Nat.find ex, (Nat.find_spec ex).1, rfl, (Nat.find_spec ex).2, fun i hi hij hP => ?_⟩
  exact Nat.find_min ex hij ⟨hi, hP⟩

open Classical in
/-- The first-return function (identity outside `P`). -/
noncomputable def frFun (x : α) : α :=
  if h : P x then Classical.choose (exists_isFR σ P h) else x

theorem frFun_spec {x : α} (hx : P x) : IsFR σ P x (frFun σ P x) := by
  unfold frFun; simp only [hx, dite_true]; exact Classical.choose_spec (exists_isFR σ P hx)

theorem frFun_of_not {x : α} (hx : ¬ P x) : frFun σ P x = x := by
  unfold frFun; simp only [hx, dite_false]

theorem frFun_injective : Injective (frFun σ P) := by
  intro x y hxy
  by_cases hx : P x <;> by_cases hy : P y
  · obtain ⟨j, hj, ex, -, hI⟩ := frFun_spec σ P hx
    obtain ⟨j', hj', ey, -, hI'⟩ := frFun_spec σ P hy
    rw [hxy] at ex
    rw [ex] at ey
    rcases lt_trichotomy j j' with hlt | rfl | hgt
    · have : (⇑σ)^[j] x = (⇑σ)^[j] ((⇑σ)^[j' - j] y) := by
        rw [← iterate_add_apply, show j + (j' - j) = j' by omega]; exact ey
      have := (σ.injective.iterate j) this
      exact absurd (this ▸ hx) (hI' (j' - j) (by omega) (by omega))
    · exact (σ.injective.iterate j) ey
    · have : (⇑σ)^[j'] y = (⇑σ)^[j'] ((⇑σ)^[j - j'] x) := by
        rw [← iterate_add_apply, show j' + (j - j') = j by omega]; exact ey.symm
      have := (σ.injective.iterate j') this
      exact absurd (this ▸ hy) (hI (j - j') (by omega) (by omega))
  · obtain ⟨_, _, _, hP, _⟩ := frFun_spec σ P hx
    rw [hxy, frFun_of_not σ P hy] at hP; exact absurd hP hy
  · obtain ⟨_, _, _, hP, _⟩ := frFun_spec σ P hy
    rw [← hxy, frFun_of_not σ P hx] at hP; exact absurd hP hx
  · rwa [frFun_of_not σ P hx, frFun_of_not σ P hy] at hxy

/-- **First return** of `σ` to `P`, as a permutation fixing every point outside `P`. -/
noncomputable def frPerm : Perm α :=
  Equiv.ofBijective (frFun σ P) (Finite.injective_iff_bijective.1 (frFun_injective σ P))

theorem frPerm_apply (x : α) : frPerm σ P x = frFun σ P x := rfl

theorem frPerm_of_not {x : α} (hx : ¬ P x) : frPerm σ P x = x := frFun_of_not σ P hx

theorem isFR_frPerm {x : α} (hx : P x) : IsFR σ P x (frPerm σ P x) := frFun_spec σ P hx

theorem frPerm_eq {x y : α} (hx : P x) (h : IsFR σ P x y) : frPerm σ P x = y :=
  isFR_unique σ P (isFR_frPerm σ P hx) h

theorem frPerm_mem_iff (x : α) : P (frPerm σ P x) ↔ P x := by
  by_cases hx : P x
  · exact ⟨fun _ => hx, fun _ => (isFR_frPerm σ P hx).choose_spec.2.2.1⟩
  · rw [frPerm_of_not σ P hx]

/-- One step of `σ` that lands in `P` is a first return. -/
theorem frPerm_eq_of_mem {x : α} (hx : P x) (h : P (σ x)) : frPerm σ P x = σ x :=
  frPerm_eq σ P hx ⟨1, by omega, rfl, h, fun i hi h1 => absurd h1 (by omega)⟩

/-- Cycles of the first return lie inside cycles of `σ`. -/
theorem sameCycle_of_frPerm {x y : α} (h : (frPerm σ P).SameCycle x y) : σ.SameCycle x y := by
  refine sameCycle_rec (frPerm σ P) (R := σ.SameCycle) ⟨fun _ => Perm.SameCycle.refl _ _,
    fun h => h.symm, fun h1 h2 => h1.trans h2⟩ (fun z => ?_) h
  by_cases hz : P z
  · obtain ⟨j, -, hj, -⟩ := isFR_frPerm σ P hz
    rw [hj]; exact sameCycle_iter σ j z
  · rw [frPerm_of_not σ P hz]

variable [DecidableEq α]

/-- Remove the point `x₀` from its cycle of `τ`. -/
def skip1 (τ : Perm α) (x₀ : α) : Perm α := swap x₀ (τ x₀) * τ

/-- **Removing one more point** from `P` is `skip1`. -/
theorem frPerm_skip (x₀ : α) :
    frPerm σ (fun z => P z ∧ z ≠ x₀) = skip1 (frPerm σ P) x₀ := by
  set τ := frPerm σ P
  by_cases h0 : P x₀
  swap
  · have hQ : (fun z => P z ∧ z ≠ x₀) = P := by
      funext z; apply propext; exact ⟨fun h => h.1, fun h => ⟨h, fun e => h0 (e ▸ h)⟩⟩
    rw [hQ]; ext z
    show τ z = swap x₀ (τ x₀) (τ z)
    rw [frPerm_of_not σ P h0, swap_self]; rfl
  ext z
  show frPerm σ _ z = swap x₀ (τ x₀) (τ z)
  have hτ0 : P (τ x₀) := (frPerm_mem_iff σ P x₀).2 h0
  by_cases hQ : P z ∧ z ≠ x₀
  · obtain ⟨j, hj, hjz, hPz, hI⟩ := isFR_frPerm σ P hQ.1
    apply frPerm_eq σ _ hQ
    have hne : τ z ≠ τ x₀ := fun e => hQ.2 (τ.injective e)
    by_cases hz0 : τ z = x₀
    · rw [hz0, swap_apply_left]
      obtain ⟨j', hj', hj'x, hP', hI'⟩ := isFR_frPerm σ P h0
      refine ⟨j' + j, by omega, ?_, ⟨hP', fun e => hne (hz0.trans e.symm)⟩, fun i hi hij => ?_⟩
      · rw [iterate_add_apply, ← hjz, hz0]; exact hj'x
      · rcases lt_trichotomy i j with h1 | rfl | h1
        · exact fun h => hI i hi h1 h.1
        · rw [← hjz, hz0]; exact fun h => h.2 rfl
        · have : (⇑σ)^[i] z = (⇑σ)^[i - j] x₀ := by
            rw [← hz0, hjz, ← iterate_add_apply, show i - j + j = i by omega]
          rw [this]; exact fun h => hI' (i - j) (by omega) (by omega) h.1
    · rw [swap_apply_of_ne_of_ne hz0 hne]
      exact ⟨j, hj, hjz, ⟨hPz, hz0⟩, fun i hi hij h => hI i hi hij h.1⟩
  · rw [frPerm_of_not σ _ hQ]
    by_cases hz : z = x₀
    · subst hz; rw [swap_apply_right]
    · have hPz : ¬ P z := fun h => hQ ⟨h, hz⟩
      rw [frPerm_of_not σ P hPz]
      refine (swap_apply_of_ne_of_ne hz ?_).symm
      intro e; rw [e] at hPz; exact hPz hτ0

end FCT

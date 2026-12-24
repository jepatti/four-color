module

public import FCT.Faces

@[expose] public section

/-!
# Shrinking removes two whole faces

If two different faces of `M` miss `K` entirely, `M.shrink K` has at least two faces fewer.
-/

namespace FCT

open Equiv Function

universe u

section PermFaces

variable {α : Type u} [Finite α] [DecidableEq α] (σ : Perm α)

theorem frPerm_fix_of_orbit {S : Finset α} {x₀ z : α} (hx : x₀ ∉ S)
    (hall : ∀ i, (⇑σ)^[i] z ∈ insert x₀ S) {i0 : ℕ} (hx0 : (⇑σ)^[i0] z = x₀) :
    frPerm σ (fun y => y ∉ S) x₀ = x₀ := by
  obtain ⟨j, _, hj, hP', _⟩ := isFR_frPerm σ (fun y => y ∉ S) (x := x₀) hx
  have hm : (⇑σ)^[j] x₀ ∈ insert x₀ S := by
    have := hall (j + i0); rwa [Function.iterate_add_apply, hx0] at this
  rw [Finset.mem_insert] at hm
  rcases hm with h | h
  · rw [hj, h]
  · exact absurd (hj ▸ h) hP'

theorem ncyc_frPerm_finset2 (z₁ z₂ : α) (hz : ¬ σ.SameCycle z₁ z₂) : ∀ S : Finset α,
    (∀ i, (⇑σ)^[i] z₁ ∈ S) → (∀ i, (⇑σ)^[i] z₂ ∈ S) →
    ncyc (frPerm σ (fun y => y ∉ S)) + 2 ≤ ncyc σ + S.card := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro h; exact absurd (h 0) (by simp)
  | @insert x₀ S hx ih =>
    intro h1 h2
    have hP : (fun y => y ∉ insert x₀ S) = fun y => (y ∉ S) ∧ y ≠ x₀ := by
      funext y; simp [and_comm]
    rw [hP, frPerm_skip, Finset.card_insert_of_notMem hx]
    set τ := frPerm σ (fun y => y ∉ S)
    have hA := ncyc_skip1_le τ x₀
    have fixed : ∀ z, (∀ i, (⇑σ)^[i] z ∈ insert x₀ S) → (¬ ∀ i, (⇑σ)^[i] z ∈ S) →
        skip1 τ x₀ = τ ∧ σ.SameCycle z x₀ := by
      intro z hall hS
      push Not at hS
      obtain ⟨i0, hi0⟩ := hS
      have hx0 : (⇑σ)^[i0] z = x₀ := by
        have := hall i0; rw [Finset.mem_insert] at this; tauto
      have hfix : τ x₀ = x₀ := frPerm_fix_of_orbit σ hx hall hx0
      refine ⟨?_, hx0 ▸ sameCycle_iter σ i0 z⟩
      unfold skip1; rw [hfix, swap_self, ← Equiv.Perm.one_def, one_mul]
    by_cases hS1 : ∀ i, (⇑σ)^[i] z₁ ∈ S
    · by_cases hS2 : ∀ i, (⇑σ)^[i] z₂ ∈ S
      · have : ncyc τ + 2 ≤ ncyc σ + S.card := ih hS1 hS2; omega
      · obtain ⟨hsk, _⟩ := fixed z₂ h2 hS2
        rw [hsk]; have : ncyc τ + 1 ≤ ncyc σ + S.card := (ncyc_frPerm_finset σ z₁ S).2 hS1; omega
    · obtain ⟨hsk, hc1⟩ := fixed z₁ h1 hS1
      by_cases hS2 : ∀ i, (⇑σ)^[i] z₂ ∈ S
      · rw [hsk]; have : ncyc τ + 1 ≤ ncyc σ + S.card := (ncyc_frPerm_finset σ z₂ S).2 hS2; omega
      · obtain ⟨_, hc2⟩ := fixed z₂ h2 hS2
        exact absurd (hc1.trans hc2.symm) hz

end PermFaces

namespace Map

variable {D : Type u} [DecidableEq D] [Finite D] (M : Map D)

theorem faces_shrink_lt2 (K : D → Prop) [DecidablePred K] {z₁ z₂ : D}
    (hz₁ : ∀ i, ¬ K ((⇑M.f)^[i] z₁)) (hz₂ : ∀ i, ¬ K ((⇑M.f)^[i] z₂))
    (hne : ¬ M.f.SameCycle z₁ z₂) : orbits (M.shrink K).f + 1 < orbits M.f := by
  classical
  have : Fintype D := Fintype.ofFinite D
  set S : Finset D := Finset.univ.filter (fun y => ¬ K y)
  have hKS : (fun y => y ∉ S) = K := by funext y; simp [S]
  have h1 := ncyc_frPerm_finset2 M.f z₁ z₂ hne S (fun i => by simp [S, hz₁ i])
    (fun i => by simp [S, hz₂ i])
  rw [hKS] at h1
  have hinv : ∀ x, K (frPerm M.f K x) ↔ K x := frPerm_mem_iff M.f K
  have hsplit := ncyc_split (frPerm M.f K) K hinv
  have hid : ncyc ((frPerm M.f K).subtypePerm (p := fun x => ¬ K x)
      (fun x => not_congr (hinv x))) = Nat.card {x // ¬ K x} := by
    have : (frPerm M.f K).subtypePerm (p := fun x => ¬ K x) (fun x => not_congr (hinv x)) = 1 := by
      ext x; simp [frPerm_of_not M.f K x.2]
    rw [this, ncyc_one]
  have hcard : S.card = Nat.card {x // ¬ K x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsh : orbits (M.shrink K).f = ncyc ((frPerm M.f K).subtypePerm hinv) := rfl
  rw [hsh, orbits_eq]
  omega

end Map

end FCT

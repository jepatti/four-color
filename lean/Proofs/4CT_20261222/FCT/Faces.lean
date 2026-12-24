module

public import FCT.Contract

@[expose] public section

/-!
# Shrinking removes whole faces

If a face of `M` misses `K` entirely, `M.shrink K` has strictly fewer faces.
-/

namespace FCT

open Equiv Function

universe u

section PermFaces

variable {α : Type u} [Finite α] [DecidableEq α] (σ : Perm α)

theorem frPerm_true : frPerm σ (fun _ => True) = σ := by
  ext x; exact frPerm_eq_of_mem σ (fun _ => True) (x := x) trivial trivial

theorem ncyc_skip1_le (τ : Perm α) (x₀ : α) : ncyc (skip1 τ x₀) ≤ ncyc τ + 1 := by
  unfold skip1
  by_cases h : τ x₀ = x₀
  · rw [h, swap_self, ← Equiv.Perm.one_def, one_mul]; omega
  · rw [ncyc_swapL_split τ x₀ (τ x₀) (Ne.symm h) ⟨1, by simp⟩]

theorem ncyc_frPerm_finset (z : α) : ∀ S : Finset α,
    ncyc (frPerm σ (fun y => y ∉ S)) ≤ ncyc σ + S.card ∧
    ((∀ i, (⇑σ)^[i] z ∈ S) → ncyc (frPerm σ (fun y => y ∉ S)) + 1 ≤ ncyc σ + S.card) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨?_, fun h => absurd (h 0) (by simp)⟩
    have : (fun y : α => y ∉ (∅ : Finset α)) = fun _ => True := by funext y; simp
    rw [this, frPerm_true]; simp
  | @insert x₀ S hx ih =>
    have hP : (fun y => y ∉ insert x₀ S) = fun y => (y ∉ S) ∧ y ≠ x₀ := by
      funext y; simp [and_comm]
    rw [hP, frPerm_skip, Finset.card_insert_of_notMem hx]
    set τ := frPerm σ (fun y => y ∉ S)
    have hA := ncyc_skip1_le τ x₀
    refine ⟨by omega, fun hall => ?_⟩
    by_cases hS : ∀ i, (⇑σ)^[i] z ∈ S
    · have := ih.2 hS; omega
    · push Not at hS
      obtain ⟨i0, hi0⟩ := hS
      have hx0 : (⇑σ)^[i0] z = x₀ := by
        have := hall i0; rw [Finset.mem_insert] at this; tauto
      have hfix : τ x₀ = x₀ := by
        obtain ⟨j, _, hj, hP', _⟩ := isFR_frPerm σ (fun y => y ∉ S) (x := x₀) hx
        have hm : (⇑σ)^[j] x₀ ∈ insert x₀ S := by
          have := hall (j + i0); rwa [Function.iterate_add_apply, hx0] at this
        rw [Finset.mem_insert] at hm
        rcases hm with h | h
        · rw [hj, h]
        · exact absurd (hj ▸ h) hP'
      have hsk : skip1 τ x₀ = τ := by
        unfold skip1; rw [hfix, swap_self, ← Equiv.Perm.one_def, one_mul]
      rw [hsk]; have := ih.1; omega

end PermFaces

namespace Map

variable {D : Type u} [DecidableEq D] [Finite D] (M : Map D)

theorem faces_shrink_lt (K : D → Prop) [DecidablePred K] {z : D}
    (hz : ∀ i, ¬ K ((⇑M.f)^[i] z)) : orbits (M.shrink K).f < orbits M.f := by
  classical
  have : Fintype D := Fintype.ofFinite D
  set S : Finset D := Finset.univ.filter (fun y => ¬ K y)
  have hKS : (fun y => y ∉ S) = K := by funext y; simp [S]
  have h1 := (ncyc_frPerm_finset M.f z S).2 (fun i => by simp [S, hz i])
  rw [hKS] at h1
  -- split the first-return permutation over `K`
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

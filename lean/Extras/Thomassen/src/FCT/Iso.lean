import FCT.MapStep

/-!
# Orbit counts and the defect are invariant under relabelling darts
Ours; nothing here comes from the Lean port.
-/

namespace FCT

open Equiv Function Relation

universe u v

theorem sameCycle_congr {α : Type u} {β : Type v} [Finite α] [Finite β] (φ : α ≃ β)
    (σ : Perm α) (τ : Perm β) (h : ∀ x, φ (σ x) = τ (φ x)) (x y : α) :
    σ.SameCycle x y ↔ τ.SameCycle (φ x) (φ y) := by
  constructor
  · intro hs
    exact sameCycle_rec σ (R := fun x y => τ.SameCycle (φ x) (φ y))
      ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun z => ⟨1, by simp [h]⟩) hs
  · intro hs
    have h' : ∀ u, φ.symm (τ u) = σ (φ.symm u) := by
      intro u; apply φ.injective; rw [h]; simp
    have := sameCycle_rec τ (R := fun u w => σ.SameCycle (φ.symm u) (φ.symm w))
      ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun z => ⟨1, by simp [h']⟩) hs
    simpa using this

theorem ncyc_congr {α : Type u} {β : Type v} [Finite α] [Finite β] (φ : α ≃ β)
    (σ : Perm α) (τ : Perm β) (h : ∀ x, φ (σ x) = τ (φ x)) : ncyc σ = ncyc τ := by
  unfold ncyc
  exact Nat.card_congr (Quotient.congr φ (fun x y => sameCycle_congr φ σ τ h x y))

theorem ncomp_congr {α : Type u} {β : Type v} (φ : α ≃ β)
    (e n f : Perm α) (e' n' f' : Perm β) (he : ∀ x, φ (e x) = e' (φ x))
    (hn : ∀ x, φ (n x) = n' (φ x)) (hf : ∀ x, φ (f x) = f' (φ x)) :
    ncomp e n f = ncomp e' n' f' := by
  unfold ncomp
  refine Nat.card_congr (Quotient.congr φ (fun x y => ?_))
  show EqvGen (linkRel e n f) x y ↔ EqvGen (linkRel e' n' f') (φ x) (φ y)
  constructor
  · intro hxy
    exact eqvGen_le (S := fun x y => EqvGen (linkRel e' n' f') (φ x) (φ y))
      ⟨fun _ => EqvGen.refl _, fun h => EqvGen.symm _ _ h, fun h1 h2 => EqvGen.trans _ _ _ h1 h2⟩
      (by rintro x y (rfl | rfl | rfl)
          · exact EqvGen.rel _ _ (Or.inl (he x))
          · exact EqvGen.rel _ _ (Or.inr (Or.inl (hn x)))
          · exact EqvGen.rel _ _ (Or.inr (Or.inr (hf x)))) hxy
  · intro hxy
    have key : ∀ u w, EqvGen (linkRel e' n' f') u w → EqvGen (linkRel e n f) (φ.symm u) (φ.symm w) := by
      intro u w huw
      refine eqvGen_le (S := fun u w => EqvGen (linkRel e n f) (φ.symm u) (φ.symm w))
        ⟨fun _ => EqvGen.refl _, fun h => EqvGen.symm _ _ h, fun h1 h2 => EqvGen.trans _ _ _ h1 h2⟩
        ?_ huw
      rintro u w (rfl | rfl | rfl)
      · refine EqvGen.rel _ _ (Or.inl ?_); apply φ.injective; rw [he]; simp
      · refine EqvGen.rel _ _ (Or.inr (Or.inl ?_)); apply φ.injective; rw [hn]; simp
      · refine EqvGen.rel _ _ (Or.inr (Or.inr ?_)); apply φ.injective; rw [hf]; simp
    simpa using key _ _ hxy

namespace Map

theorem defect_congr {D : Type u} {D' : Type v} [Finite D] [Finite D'] (φ : D ≃ D')
    (M : Map D) (M' : Map D') (he : ∀ x, φ (M.e x) = M'.e (φ x))
    (hn : ∀ x, φ (M.n x) = M'.n (φ x)) (hf : ∀ x, φ (M.f x) = M'.f (φ x)) :
    M.defect = M'.defect := by
  unfold defect
  rw [Nat.card_congr φ, components_eq, components_eq, ncomp_congr φ _ _ _ _ _ _ he hn hf,
    orbits_eq, orbits_eq, orbits_eq, orbits_eq, orbits_eq, orbits_eq,
    ncyc_congr φ _ _ he, ncyc_congr φ _ _ hn, ncyc_congr φ _ _ hf]

end Map

end FCT

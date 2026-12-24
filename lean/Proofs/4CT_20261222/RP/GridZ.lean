module

public import RP.GridColor

@[expose] public section

/-!
# The grid lemma on integer pixels

`grid_coloring_Z`: the same statement as `RP.grid_coloring`, for pixels `(i, j) ∈ ℤ × ℤ` in the
square box `|i|, |j| ≤ M`.
-/

namespace RP

open Classical

/-- Integer pixels sharing a side. -/
def ZAdj (P Q : ℤ × ℤ) : Prop :=
  (P.1 = Q.1 ∧ (P.2 + 1 = Q.2 ∨ Q.2 + 1 = P.2)) ∨ (P.2 = Q.2 ∧ (P.1 + 1 = Q.1 ∨ Q.1 + 1 = P.1))

theorem zadj_symm {P Q : ℤ × ℤ} (h : ZAdj P Q) : ZAdj Q P := by
  unfold ZAdj at *; omega

/-- The pixel box `|i|, |j| ≤ M`. -/
def InBox (M : ℕ) (P : ℤ × ℤ) : Prop := -(M : ℤ) ≤ P.1 ∧ P.1 ≤ M ∧ -(M : ℤ) ≤ P.2 ∧ P.2 ≤ M

theorem grid_coloring_Z (h4 : FCT.FourColorStatement) (M : ℕ) {ι : Type} (ℓ : ℤ × ℤ → ι)
    (hconn : ∀ P Q, InBox M P → InBox M Q → ℓ P = ℓ Q →
      Relation.ReflTransGen (fun A B => ZAdj A B ∧ InBox M A ∧ InBox M B ∧ ℓ A = ℓ B) P Q) :
    ∃ c : ι → Fin 4, ∀ P Q, InBox M P → InBox M Q → ZAdj P Q → ℓ P ≠ ℓ Q → c (ℓ P) ≠ c (ℓ Q) := by
  let toZ : Fin (2 * M + 1) × Fin (2 * M + 1) → ℤ × ℤ := fun p =>
    ((p.1.val : ℤ) - M, (p.2.val : ℤ) - M)
  let ofZ : ℤ × ℤ → Fin (2 * M + 1) × Fin (2 * M + 1) := fun P =>
    (⟨min (P.1 + M).toNat (2 * M), by omega⟩, ⟨min (P.2 + M).toNat (2 * M), by omega⟩)
  have toZ_box : ∀ p, InBox M (toZ p) := by
    intro p; have := p.1.2; have := p.2.2; simp only [InBox, toZ]; omega
  have toZ_ofZ : ∀ P, InBox M P → toZ (ofZ P) = P := by
    intro P hP; simp only [InBox] at hP; simp only [toZ, ofZ]; ext <;> simp <;> omega
  have ofZ_toZ : ∀ p, ofZ (toZ p) = p := by
    intro p; have := p.1.2; have := p.2.2
    simp only [toZ, ofZ]; ext <;> simp <;> omega
  have adj_of : ∀ P Q, InBox M P → InBox M Q → ZAdj P Q → SideAdj (ofZ P) (ofZ Q) := by
    intro P Q hP hQ h
    simp only [InBox] at hP hQ
    simp only [SideAdj, ZAdj, ofZ, Fin.ext_iff] at h ⊢
    omega
  obtain ⟨c, hc⟩ := grid_coloring h4 (by omega) (by omega) (ℓ ∘ toZ) (by
    intro p q hpq
    have h := hconn (toZ p) (toZ q) (toZ_box p) (toZ_box q) hpq
    rw [← ofZ_toZ p, ← ofZ_toZ q]
    refine Relation.ReflTransGen.lift ofZ (fun A B hAB => ?_) _ _ h
    obtain ⟨hadj, hA, hB, hl⟩ := hAB
    refine ⟨adj_of A B hA hB hadj, ?_⟩
    simp only [Function.comp, toZ_ofZ A hA, toZ_ofZ B hB, hl])
  refine ⟨c, fun P Q hP hQ hadj hne => ?_⟩
  have := hc (ofZ P) (ofZ Q) (adj_of P Q hP hQ hadj) (by simp [Function.comp, toZ_ofZ P hP,
    toZ_ofZ Q hQ, hne])
  simpa [Function.comp, toZ_ofZ P hP, toZ_ofZ Q hQ] using this

end RP

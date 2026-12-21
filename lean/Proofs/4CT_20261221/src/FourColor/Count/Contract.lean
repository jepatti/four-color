-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Count.Basic

/-!
# Colorings across the edge contraction of the Kempe induction (counting form)

`cEquiv`: a coloring of `G` is the same as a coloring of the contracted darts plus the two
colors of the deleted darts; `coloring_ext_iff`: which of these are colorings of `G`.
Color lemmas `colA`, `colA4`, `colB`, `colB2` are finite table facts.
-/

namespace FourColor
namespace Count

open Color Hypermap

noncomputable section


variable {D : Type*} [Fintype D] [DecidableEq D] {G : Hypermap D} {z : D} {hez : G.edge z ≠ z}

/-- Colorings of the darts of `G`, split across the contraction. -/
def cEquiv (G : Hypermap D) (z : D) (hez : G.edge z ≠ z) :
    (D → Color) ≃ ((Walkup (G.walkupN z) (contractDart G z hez) → Color) × (Color × Color)) where
  toFun k := (k ∘ contractProj, k z, k (G.edge z))
  invFun p := contractExtend p.1 p.2.1 p.2.2
  left_inv k := by
    funext x
    by_cases h1 : x = z
    · subst h1; simp
    · by_cases h2 : x = G.edge z
      · subst h2; simp
      · show contractExtend (k ∘ contractProj) (k z) (k (G.edge z)) x = k x
        rw [contractExtend_of_ne h1 h2]; rfl
  right_inv p := by
    obtain ⟨k1, cz, cez⟩ := p
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext u; exact contractExtend_contractProj u
    · exact contractExtend_z
    · exact contractExtend_ez

theorem sum_cEquiv (F : (D → Color) → ℕ) :
    ∑ k, F k = ∑ k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color,
      ∑ p : Color × Color, F (contractExtend k1 p.1 p.2) := by
  rw [← (cEquiv G z hez).symm.sum_comp, Fintype.sum_prod_type]
  rfl

omit [Fintype D] in
/-- Which split colorings are colorings of `G`. -/
theorem coloring_ext_iff (hp : G.Plain) (hnid : ∀ x : D, G.node x ≠ x)
    (k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color) (cz cez : Color) :
    G.Coloring (contractExtend k1 cz cez) ↔
      (contract G z hez).Coloring k1 ∧ cz ≠ cez ∧ contractExtend k1 cz cez (G.face z) = cz ∧
        contractExtend k1 cz cez (G.face (G.edge z)) = cez := by
  constructor
  · intro hk
    have h1 := contract_coloring (hez := hez) hp hnid hk
    have h2 : contractExtend k1 cz cez ∘ contractProj = k1 := funext fun u => contractExtend_contractProj u
    rw [h2] at h1
    refine ⟨h1, ?_, ?_, ?_⟩
    · intro h
      have := hk.edge z
      rw [contractExtend_ez, contractExtend_z] at this
      exact this h.symm
    · rw [hk.face z, contractExtend_z]
    · rw [hk.face (G.edge z), contractExtend_ez]
  · rintro ⟨h1, h2, h3, h4⟩
    exact contract_coloring_lift hp hnid h1 h2 h3 h4

/-- Split an indicator along an equivalence with a conjunction (instances unified, not synthesized,
for the left-hand side). -/
theorem ite_one_of_iff {P Q R : Prop} {_ : Decidable P} [Decidable Q] [Decidable R]
    (h : P ↔ Q ∧ R) :
    (if P then (1 : ℕ) else 0) = (if Q then 1 else 0) * (if R then 1 else 0) := by
  by_cases hQ : Q <;> by_cases hR : R <;> simp [hQ, hR, h]

/-- Pull a proposition out of an indicator sum. -/
theorem sum_ite_and {α : Type*} [Fintype α] (A : Prop) (B : α → Prop) [Decidable A] [DecidablePred B] :
    (∑ p, if A ∧ B p then (1 : ℕ) else 0) = (if A then 1 else 0) * ∑ p, if B p then 1 else 0 := by
  by_cases hA : A <;> simp [hA]

theorem colA (X c c' : Color) :
    (∑ p : Color × Color, if p.1 ≠ p.2 ∧ p.2 = X ∧ p.2 + p.1 = c ∧ p.1 + p.2 = c' then 1 else 0)
      = if c = c' ∧ c ≠ 0 then 1 else 0 := by
  rw [Fintype.sum_prod_type]; simp only [sum_color]
  cases X <;> cases c <;> cases c' <;> decide

theorem colA4 (c c' : Color) :
    (∑ p : Color × Color, if p.1 ≠ p.2 ∧ p.2 + p.1 = c ∧ p.1 + p.2 = c' then 1 else 0)
      = 4 * if c = c' ∧ c ≠ 0 then 1 else 0 := by
  rw [Fintype.sum_prod_type]; simp only [sum_color]
  cases c <;> cases c' <;> decide

theorem colB (A B c : Color) :
    (∑ ab : Color × Color, if ab.1 ≠ ab.2 ∧ ab.1 + ab.2 = c ∧ ab.1 = A ∧ ab.2 = B then 1 else 0)
      = if A ≠ B ∧ A + B = c then 1 else 0 := by
  rw [Fintype.sum_prod_type]; simp only [sum_color]
  cases A <;> cases B <;> cases c <;> decide

theorem colB2 (X1 X2 Y c : Color) :
    (X2 + Y ≠ Y + X1 ∧ X2 + Y + (Y + X1) = c) ↔ (X1 ≠ X2 ∧ X2 + X1 = c) := by
  cases X1 <;> cases X2 <;> cases Y <;> cases c <;> decide

theorem colB3 (X1 X2 c : Color) :
    (∑ p : Color × Color, if p.1 ≠ p.2 ∧ p.1 = X1 ∧ p.2 = X2 ∧ p.2 + p.1 = c then 1 else 0)
      = if X1 ≠ X2 ∧ X2 + X1 = c then 1 else 0 := by
  rw [Fintype.sum_prod_type]; simp only [sum_color]
  cases X1 <;> cases X2 <;> cases c <;> decide

end

end Count
end FourColor

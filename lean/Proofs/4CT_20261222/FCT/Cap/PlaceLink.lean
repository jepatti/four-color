module

public import FCT.Cap.Tree
public import FCT.Mirror

@[expose] public section

/-! From placement certificates to `NoPlace`: a placement pattern that fits the letters of a hub in a
Good map would place a reducible configuration there. -/
namespace FCT.Cap
open FCT.LD FCT.Map FCT.Dred Function

/-- no rotation of `P` fits the letters of any hub of degree `n` in a Good map -/
def NoFitR (n : ℕ) (P : Pat) : Prop :=
  ∀ (D : Type) [DecidableEq D] [Finite D] (G : Map D), Good G → ∀ z, minimalPeriod G.f z = n →
    ∀ r < n, (rotPat n r P).fits (fun p => letter G z (stdA n) p) = false

theorem fits_rot_letter {n : ℕ} (hn0 : 0 < n) {P : Pat} (hpos : ∀ c ∈ P.2, c.1 < 1 + 5 * n)
    {D : Type} [Finite D] {G : Map D} {z : D} (hn : minimalPeriod G.f z = n) (r : ℕ) :
    (rotPat n r P).fits (fun p => letter G z (stdA n) p) = P.fits (fun p => letter G ((G.f^[r]) z) (stdA n) p) := by
  rw [fits_rotPat]
  simp only [Pat.fits]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h c hc
    have := h c hc; have e := letter_rot hn hn0 r (hpos c hc)
    simp only [cfits, Bool.and_eq_true, decide_eq_true_eq] at this ⊢; rw [e]; exact this
  · intro h c hc
    have := h c hc; have e := letter_rot hn hn0 r (hpos c hc)
    simp only [cfits, Bool.and_eq_true, decide_eq_true_eq] at this ⊢; rw [← e]; exact this

end FCT.Cap

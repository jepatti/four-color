module

public import FCT.LD.Pop
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# From value patterns to the search tables

A pattern is a value (+1 receive, -1 send, 0 configuration) and constraints `(position, lo, hi)`.
`mkRing` builds the layered-search tables for a list of patterns and an order of the positions;
`reach_of_word` turns every word that avoids the configurations into a run of the search whose final
sum bounds the word's total value.
-/

namespace FCT.LD

abbrev Pat := ℤ × List (ℕ × ℕ × ℕ)

def cfits (w : ℕ → ℕ) (c : ℕ × ℕ × ℕ) : Bool := decide (c.2.1 ≤ w c.1) && decide (w c.1 ≤ c.2.2)

def Pat.fits (P : Pat) (w : ℕ → ℕ) : Bool := P.2.all (cfits w)

/-- Simple duplicate-free list. -/
def dedupN : List ℕ → List ℕ
  | [] => []
  | x :: xs => let r := dedupN xs; bif r.contains x then r else x :: r

theorem mem_dedupN : ∀ (l : List ℕ) (x : ℕ), x ∈ l → x ∈ dedupN l
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    simp only [dedupN]
    rcases List.mem_cons.mp h with rfl | h'
    · cases hc : (dedupN ys).contains x
      · simp
      · simpa using hc
    · have := mem_dedupN ys x h'
      cases (dedupN ys).contains y <;> simp [this]

/-! ### Semantics of the tables along a word -/

section word
variable (w : ℕ → ℕ)

end word

/-! ### masks of Boolean combinations -/

section main
variable (w : ℕ → ℕ)

end main

end FCT.LD

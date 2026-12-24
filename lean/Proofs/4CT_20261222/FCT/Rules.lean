module

public import FCT.Atlas

@[expose] public section

/-!
# Discharging rules on maps, and their outlets at a hub

A rule is an atlas rooted at a sender dart `w` (position 0 = the sender's face, position 1 = the
receiver's face `e w`) with degree ranges; degrees are capped at 12 (`cap`). `ruleFits G R w`.
`alias_door`: an atlas `B` rooted at a door of `A` lives inside `A` when every position of `B` has an
alias `(q, c)` in `A` justified by a fact. `outB_sound` (sender at the hub) and `outA_sound`
(receiver at the hub) turn certificates into the two outlet facts the charge bound needs.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function FCT.Dred

universe u

variable {D : Type u} [Finite D] {G : Map D}

def cap (d : ℕ) : ℕ := min d 12

/-- The (capped) degree of the face of `door p`. -/
noncomputable def letter (G : Map D) (x : D) (A : Atlas) (p : ℕ) : ℕ :=
  cap (minimalPeriod G.f (door G x A p))

structure Rule where
  A : Atlas
  cons : List (ℕ × ℕ × ℕ)

def InRange (l : ℕ) (c : ℕ × ℕ × ℕ) : Prop := c.2.1 ≤ l ∧ l ≤ c.2.2

def ruleFits (G : Map D) (R : Rule) (w : D) : Prop :=
  ∀ c ∈ R.cons, InRange (letter G w R.A c.1) c

theorem per_of_letter {x : D} {A : Atlas} {p l : ℕ} (hl : l < 12) (h : letter G x A p = l) :
    minimalPeriod G.f (door G x A p) = l := by
  unfold letter cap at h; omega

/-- The standard hub atlas for a hub of degree `n`: 0 hub, `1+i` spoke `i`, `1+n+i` hat `i`,
`1+2n+3i+j-1` fan `j` of spoke `i`. -/
def stdPar (n p : ℕ) : ℕ :=
  if p ≤ n then 0 else if p ≤ 2 * n then 1 + (p - n) % n else 1 + (p - 1 - 2 * n) / 3

def stdOff (n p : ℕ) : ℤ :=
  if p = 0 then 0 else if p ≤ n then ((p - 1 : ℕ) : ℤ) else if p ≤ 2 * n then 2
  else 2 + (((p - 1 - 2 * n) % 3 + 1 : ℕ) : ℤ)

def stdA (n : ℕ) : Atlas :=
  { par := (List.range (1 + 5 * n)).map (stdPar n), poff := (List.range (1 + 5 * n)).map (stdOff n) }

def inR (l : ℕ) (c : ℕ × ℕ × ℕ) : Bool := decide (c.2.1 ≤ l) && decide (l ≤ c.2.2)

end FCT.Map

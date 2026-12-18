import FourColor.Chromogram

/-!
# Co-closure by ranked descent, with a color permutation chosen per trace

The port's `kempeCoclosure_of_rank` answers every chromogram matching the trace `et` itself. A Kempe-closed
predicate is closed under color permutations, so it is enough to answer the chromograms of ONE permuted copy
`et.map g`, where `g` may depend on `et`. This is what lets each family of ring colorings use its own
color pairing (ab|cd, ac|bd or ad|bc) in a symbolic Kempe step.
-/

namespace FourColor.Sym

open FourColor

theorem kempeCoclosure_of_rank_perm {P S : List Color → Prop} (rank : List Color → ℕ)
    (hcert : ∀ et, S et → ∃ g : EdgePerm, ∀ w, matchg [] (et.map g) w →
      ∃ et', matchg [] et' w ∧
        (P et' ∨ ∃ g' : EdgePerm, S (et'.map g') ∧ rank (et'.map g') < rank et))
    {et : List Color} (hS : S et) : KempeCoclosure P et := by
  have key : ∀ n et, rank et = n → S et → KempeCoclosure P et := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro et hn hSet P1 hP1 hP1et
      obtain ⟨g, hg⟩ := hcert et hSet
      -- the closed predicate also holds the permuted trace, and supplies a chromogram matching it
      have hP1g : P1 (et.map g) := (hP1 et hP1et).1 g
      obtain ⟨-, w, hmw, hwP1⟩ := hP1 (et.map g) hP1g
      obtain ⟨et', hmw', hcase⟩ := hg w hmw
      have hP1et' : P1 et' := hwP1 et' hmw'
      rcases hcase with hPet' | ⟨g', hSg, hlt⟩
      · exact ⟨et', hPet', hP1et'⟩
      · exact ih (rank (et'.map g')) (hn ▸ hlt) _ rfl hSg P1 hP1 ((hP1 et' hP1et').1 g')
  exact key (rank et) et rfl hS

end FourColor.Sym

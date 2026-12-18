import WinnMayer.Present5
import WinnMayer.Euler

/-!
# A minimal counterexample has a face of arity at least seven

Every minimal counter-example to the four color theorem has a face of arity at
least seven (in the dual triangulation: a vertex of degree at least seven).

The proof uses five configurations described from scratch (`WinnMayer.Configs`),
their certificates computed in Lean (`WinnMayer.RedA` … `RedE`), no discharging
rules (Euler's formula gives a pentagon, `WinnMayer.Euler`), and a hub-5
presentation (`WinnMayer.Present5`).  From the port of Gonthier's proof it uses
the library: hypermaps, `redpart`, the embedding theorem and the bulk
certificate checker.
-/

namespace FourColor.WinnMayer

open FourColor FourColor.Hypermap

theorem minimalCounterExample_has_arity_ge_seven
    {D : Type} [Finite D] {G : Hypermap D} (hmin : G.MinimalCounterExample) :
    ∃ x, 7 ≤ G.arity x := by
  by_contra hno
  push Not at hno
  have hmax : ∀ y, G.arity y ≤ 6 := fun y => Nat.lt_succ_iff.mp (hno y)
  obtain ⟨x, hx⟩ := exists_arity_five hmin hmax
  exact excludeC present5 G x ⟨hmin, hmin.pentagonal, hmax⟩ hx

end FourColor.WinnMayer

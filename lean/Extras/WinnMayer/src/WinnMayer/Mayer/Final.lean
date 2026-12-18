import WinnMayer.Mayer.Present5
import WinnMayer.Mayer.Present6
import WinnMayer.Mayer.Present7

/-!
# Mayer's 7s

In a minimal counter-example to the four color theorem, some face has arity at least 8, or two
adjacent faces both have arity 7.  Dually: a minimal counter-example whose vertices all have degree
at most 7 has two adjacent vertices of degree 7 (Mayer 1975, result (4)).

Twelve configurations (eleven classical ones, plus W5 = a 5 surrounded by five 6s, Chojnacki/Winn),
two discharging rules (a 5 sends 10 or 5 to an adjacent 7 whose two shared neighbors are 6s),
and presentations for hubs 5, 6, 7.
-/

namespace FourColor.WinnMayer.Mayer

open FourColor FourColor.Hypermap

theorem minimalCounterExample_big_or_adjacent_sevens
    {D : Type} [Finite D] {G : Hypermap D} (hmin : G.MinimalCounterExample) :
    (∃ x, 8 ≤ G.arity x) ∨ (∃ y, G.arity y = 7 ∧ G.arity (G.edge y) = 7) := by
  by_contra hno
  push Not at hno
  obtain ⟨h8, h77⟩ := hno
  have hmax : ∀ y, G.arity y ≤ 7 := fun y => Nat.lt_succ_iff.mp (h8 y)
  have hgeo : G.PlanarPlainCubicConnected :=
    ⟨⟨⟨hmin.plain, hmin.cubic⟩, hmin.connected⟩, hmin.planar⟩
  obtain ⟨x, hx⟩ := G.Mposz_dscore hgeo
  have hv : MayerHub G x := ⟨hmin, hmin.pentagonal, hmax, h77, hx⟩
  have hlo : 5 ≤ G.arity x := hmin.pentagonal x
  have hhi : G.arity x ≤ 7 := hmax x
  interval_cases h : G.arity x
  · exact excludeM presentM5 G x hv h
  · exact excludeM presentM6 G x hv h
  · exact excludeM presentM7 G x hv h

end FourColor.WinnMayer.Mayer

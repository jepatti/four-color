import WinnMayer.Winn.Present5

/-!
# Winn's lemma for pentagons

In a minimal counter-example, every face of arity 5 has an adjacent face of arity at least 7
(dual: every vertex of degree 5 has a neighbor of degree at least 7; Winn 1937, Theorem II, for
degree 5).  No discharging rules.  Uses the Mayer and L₂ configuration lists
(including W5, a 5 surrounded by five 6s, which is where this lemma needs Chojnacki's reduction).
-/

namespace FourColor.WinnMayer.Winn

open FourColor FourColor.Hypermap

theorem pentagon_touches_major {D : Type} [Finite D] {G : Hypermap D} (hmin : G.MinimalCounterExample)
    (x : D) (h5 : G.arity x = 5) : ∃ j, 7 ≤ G.arity (G.edge (G.face^[j] x)) := by
  by_contra h
  push Not at h
  exact excludeW presentW5 G x ⟨hmin, hmin.pentagonal, fun j => Nat.lt_succ_iff.mp (h j), fun h6 => absurd h6 (by omega)⟩ h5

end FourColor.WinnMayer.Winn

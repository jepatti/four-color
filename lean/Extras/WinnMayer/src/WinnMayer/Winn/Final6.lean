import WinnMayer.Winn.Present6
import WinnMayer.Winn.Final5

/-!
# Winn's lemma for hexagons, up to the all-hexagon wheel

In a minimal counter-example, every face of arity 6 has an adjacent face of arity at least 7, or all
six of its neighbors have arity 6.  (Dual: a degree-6 vertex touches a major vertex unless it is
surrounded by six 6s.)  No discharging rules.  The all-6 wheel 6:666666 is not
D-reducible and has no safe contract of up to 8 edges by our tools; Winn/Errera reduce it by a Kempe
ring argument, which is not formalised here.
-/

namespace FourColor.WinnMayer.Winn

open FourColor FourColor.Hypermap

theorem hexagon_touches_major_or_all_six {D : Type} [Finite D] {G : Hypermap D}
    (hmin : G.MinimalCounterExample) (x : D) (h6 : G.arity x = 6) :
    (∃ j, 7 ≤ G.arity (G.edge (G.face^[j] x))) ∨ (∀ j < 6, G.arity (G.edge (G.face^[j] x)) = 6) := by
  by_contra h
  push Not at h
  obtain ⟨hs, j, hj, hne⟩ := h
  exact excludeW presentW6 G x
    ⟨hmin, hmin.pentagonal, fun j => Nat.lt_succ_iff.mp (hs j), fun _ => ⟨j, hj, hne⟩⟩ h6

/-- **Winn's lemma** (degree 5 fully, degree 6 up to the all-6 wheel), as one statement. -/
theorem minor_touches_major {D : Type} [Finite D] {G : Hypermap D}
    (hmin : G.MinimalCounterExample) (x : D) (hx : G.arity x ≤ 6) :
    (∃ j, 7 ≤ G.arity (G.edge (G.face^[j] x))) ∨
      (G.arity x = 6 ∧ ∀ j < 6, G.arity (G.edge (G.face^[j] x)) = 6) := by
  have h5 := hmin.pentagonal x
  rcases (show G.arity x = 5 ∨ G.arity x = 6 by omega) with h | h
  · exact Or.inl (pentagon_touches_major hmin x h)
  · rcases hexagon_touches_major_or_all_six hmin x h with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h, h'⟩

end FourColor.WinnMayer.Winn

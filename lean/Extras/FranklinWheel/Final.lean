module

public import FCT.Place
public import FranklinWheel.Main
public import FranklinWheel.MergeMin
public import FranklinWheel.Clean

@[expose] public section

/-!
# Franklin's wheel is in no minimal counterexample

Only the sizes of the hub and of its neighbors are assumed. The short-ring facts show that the wheel
appears cleanly (`FranklinShape.toAt`), the merged map has fewer faces and so can be colored
(`FranklinAt.merged_colorableF`), and `FranklinAt.colorable` turns that coloring into one of the
whole map, with at most one exchange of a Kempe chain.
-/

namespace FCT.Map

open Function

/-- **Franklin's wheel**: no minimal counterexample has a face with `n ≥ 5` sides surrounded by
`n - 2` hexagons and two neighboring pentagons. -/
theorem no_franklin_wheel {D : Type} [DecidableEq D] [Finite D] {G : Map D} (hG : Good G)
    (x : D) (n : ℕ) : ¬ G.FranklinWheel x n := by
  intro hw
  have hs : G.FranklinShape x n := ⟨hw, fun i _ j _ => by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply minimalPeriod_eq_prime
    · exact hG.hc _
    · exact fun e => cubic_ne hG.hp hG.hb _ e⟩
  have ha := hs.toAt hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc
  exact hG.hnc (ha.colorable hG.hP hG.hp (ha.merged_colorableF hG.hp hG.hP hG.hb hG.hmin))

end FCT.Map

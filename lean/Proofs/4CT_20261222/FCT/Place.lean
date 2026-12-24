module

public import FCT.Atlas
public import FCT.Embed2

@[expose] public section

/-!
# A placement of a configuration around a hub gives a contradiction

`place_sound`: if a configuration `C` passes `embOK` and a naming of its darts in a hub atlas passes
`realOK` against the facts derived by `runF`, and `C` is reducible, then no Good map has a hub dart
`x` whose atlas faces have the lengths `lenL`.
-/

namespace FCT.Map

open Equiv Function FCT.Dred

/-- A Good map: a minimal counterexample in the form used by `fourColor_of_noGood`. -/
structure Good {D : Type} (G : Map D) : Prop where
  hP : G.Planar
  hp : G.Plain
  hb : G.Bridgeless
  hc : G.Cubic
  hn : G.NoPinch
  hmin : G.MinBelow
  hnc : ¬ G.FourColorable

/-- `C` is reducible: it occurs in no Good map. -/
def Reducible (C : Conf) : Prop :=
  ∀ (D : Type) [DecidableEq D] [Finite D] (G : Map D), Good G → Occ C G → False

/-- The form the reducibility theorems for single configurations provide. -/
theorem reducible_of {C : Conf} (h : ∀ (D : Type) [DecidableEq D] [Finite D] (G : Map D),
    G.Planar → G.Plain → G.Bridgeless → G.MinBelow → Occ C G → G.FourColorable) : Reducible C :=
  fun D _ _ G hG o => hG.hnc (h D G hG.hP hG.hp hG.hb hG.hmin o)

end FCT.Map

import WinnMayer.Configs

/-!
# Three more small configurations for the local lemma L₂

Described from scratch like `WinnMayer.Configs` (kernel triangles + degrees; programs found by search;
all three are D-reducible):

* `cfF` — three 5s and two 6s: a 5–5 edge whose two apexes are a 6 and a 5, the last 5's far
  neighbor a 6 (kernel of five vertices, three triangles); ring 8.
* `cfG` — three 5s and three 6s (six vertices, four triangles); ring 8.
* `cfH` — two 5s and four 6s (six vertices, four triangles); ring 9.
-/

namespace FourColor.WinnMayer

def cfF : Config := ⟨false, [0],
  [.H, .R 6, .H, .R 1, .H, .R 2, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .Y, .Y]⟩
def cfG : Config := ⟨false, [0],
  [.H, .R 7, .H, .R 7, .H, .R 1, .H, .R 2, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .Y, .Y]⟩
def cfH : Config := ⟨false, [0],
  [.H, .R 8, .H, .R 8, .H, .R 1, .H, .R 2, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 2, .Y, .Y, .R 1, .Y, .Y, .Y]⟩

theorem cfF_shape : kernelArities cfF.prog = [5, 5, 5, 6, 6] ∧ cprsize cfF.prog = 8 := by decide +kernel
theorem cfG_shape : kernelArities cfG.prog = [5, 5, 5, 6, 6, 6] ∧ cprsize cfG.prog = 8 := by decide +kernel
theorem cfH_shape : kernelArities cfH.prog = [5, 5, 6, 6, 6, 6] ∧ cprsize cfH.prog = 9 := by decide +kernel

/-- The configurations of the local lemma: the five of the seven-neighbor theorem and the three above. -/
def l2Configs : List Config := [cfA, cfB, cfC, cfD, cfE, cfF, cfG, cfH]

end FourColor.WinnMayer

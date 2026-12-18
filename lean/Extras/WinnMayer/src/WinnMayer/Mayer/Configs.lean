import WinnMayer.L2.Configs

/-!
# The configurations of the Mayer-case proof beyond those of L₂

Kernel triangles + degrees of seven classical configurations and `cfW`, a pentagon surrounded by
five hexagons (Chojnacki's reduction, quoted by Winn 1937 as G).  Programs found by search.
`[0]` = D-reducible; the C-reducible ones carry a contract.
-/

namespace FourColor.WinnMayer

/-- [5, 5, 7, 5, 5], ring 8, D-reducible. -/
def cfM24 : Config := ⟨false, [0],
  [.H, .R 7, .H, .R 7, .H, .R 2, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y]⟩
theorem cfM24_shape : kernelArities cfM24.prog = [5, 5, 5, 5, 7] ∧ cprsize cfM24.prog = 8 := by decide +kernel
/-- [5, 6, 7, 5, 5], ring 9, C-reducible. -/
def cfM26 : Config := ⟨false, [0],
  [.H, .R 8, .H, .R 2, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y]⟩
theorem cfM26_shape : kernelArities cfM26.prog = [5, 5, 5, 6, 7] ∧ cprsize cfM26.prog = 9 := by decide +kernel
/-- [5, 6, 7, 5, 6, 5], ring 10, D-reducible. -/
def cfM33 : Config := ⟨false, [0],
  [.H, .R 2, .H, .R 1, .H, .R 6, .H, .R 2, .Y, .R 1, .H, .R 2, .Y, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y]⟩
theorem cfM33_shape : kernelArities cfM33.prog = [5, 5, 5, 6, 6, 7] ∧ cprsize cfM33.prog = 10 := by decide +kernel
/-- [5, 7, 6, 5, 6, 6], ring 11, C-reducible. -/
def cfM47 : Config := ⟨false, [0],
  [.H, .R 1, .H, .R 9, .H, .R 1, .H, .R 9, .Y, .R 1, .H, .R 3, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .R 1, .Y, .R 3, .Y, .Y, .Y]⟩
theorem cfM47_shape : kernelArities cfM47.prog = [5, 5, 6, 6, 6, 7] ∧ cprsize cfM47.prog = 11 := by decide +kernel
/-- [5, 6, 7, 6, 6, 5, 5], ring 11, D-reducible. -/
def cfM59 : Config := ⟨false, [0],
  [.H, .R 1, .H, .R 10, .H, .R 2, .Y, .H, .R 7, .H, .R 1, .Y, .H, .R 1, .H, .R 2, .Y, .R 1, .Y, .R 4, .Y, .Y, .R 1, .Y, .Y, .Y]⟩
theorem cfM59_shape : kernelArities cfM59.prog = [5, 5, 5, 6, 6, 6, 7] ∧ cprsize cfM59.prog = 11 := by decide +kernel
/-- [5, 7, 6, 5, 6, 6, 6], ring 12, D-reducible. -/
def cfM76 : Config := ⟨false, [0],
  [.H, .R 1, .H, .R 10, .H, .R 1, .H, .R 10, .Y, .R 1, .H, .R 3, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .R 3, .Y, .Y, .Y]⟩
theorem cfM76_shape : kernelArities cfM76.prog = [5, 5, 6, 6, 6, 6, 7] ∧ cprsize cfM76.prog = 12 := by decide +kernel
/-- [5, 6, 7, 5, 6, 6, 6, 6], ring 12, D-reducible. -/
def cfM100 : Config := ⟨false, [0],
  [.H, .R 1, .H, .R 10, .H, .R 1, .H, .R 2, .Y, .H, .R 6, .H, .R 2, .Y, .Y, .R 1, .Y, .H, .R 1, .H, .R 2, .Y, .R 1, .Y, .R 3, .Y, .R 1, .Y, .Y, .Y]⟩
theorem cfM100_shape : kernelArities cfM100.prog = [5, 5, 6, 6, 6, 6, 6, 7] ∧ cprsize cfM100.prog = 12 := by decide +kernel
/-- [5, 6, 6, 6, 6, 6], ring 10, C-reducible. -/
def cfW : Config := ⟨false, [0],
  [.H, .R 1, .H, .R 8, .H, .R 1, .H, .R 2, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 2, .Y, .Y, .R 1, .Y, .Y, .Y]⟩
theorem cfW_shape : kernelArities cfW.prog = [5, 6, 6, 6, 6, 6] ∧ cprsize cfW.prog = 10 := by decide +kernel

/-- The twelve configurations of the Mayer-case proof. -/
def mayerConfigs : List Config := [cfA, cfB, cfG, cfH, cfM24, cfM26, cfM33, cfM47, cfM59, cfM76, cfM100, cfW]

end FourColor.WinnMayer

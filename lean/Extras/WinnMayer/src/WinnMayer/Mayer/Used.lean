import WinnMayer.Mayer.Configs
import WinnMayer.Lift.ConfigW5

/-! The Mayer configurations as used: one construction program (quiz root) each, chosen by the
 search, with their contracts.  `cfW5` (5 surrounded by five 6s) is in `WinnMayer.Lift.ConfigW5`. -/

namespace FourColor.WinnMayer

def cuM1 : Config := ⟨false, [0], [.H, .R 1, .H, .R 5, .H, .R 2, .H, .R 1, .Y, .R 2, .Y, .Y, .Y]⟩
theorem cuM1_shape : kernelArities cuM1.prog = [5, 5, 5, 5] ∧ cprsize cuM1.prog = 6 := by decide +kernel
def cuM2 : Config := ⟨false, [0], [.H, .R 1, .H, .R 6, .H, .R 2, .H, .R 1, .Y, .R 3, .Y, .Y, .Y, .Y]⟩
theorem cuM2_shape : kernelArities cuM2.prog = [5, 5, 5, 6] ∧ cprsize cuM2.prog = 7 := by decide +kernel
def cuM8 : Config := ⟨false, [0], [.H, .R 1, .H, .R 1, .H, .R 5, .H, .R 2, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y]⟩
theorem cuM8_shape : kernelArities cuM8.prog = [5, 5, 5, 6, 6, 6] ∧ cprsize cuM8.prog = 8 := by decide +kernel
def cuM12 : Config := ⟨false, [0], [.H, .R 1, .H, .R 1, .H, .R 6, .H, .R 2, .H, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y]⟩
theorem cuM12_shape : kernelArities cuM12.prog = [5, 5, 6, 6, 6, 6] ∧ cprsize cuM12.prog = 9 := by decide +kernel
def cuM24 : Config := ⟨false, [0], [.H, .R 1, .H, .R 7, .H, .R 2, .H, .R 1, .H, .R 1, .Y, .R 3, .Y, .Y, .Y, .Y, .Y]⟩
theorem cuM24_shape : kernelArities cuM24.prog = [5, 5, 5, 5, 7] ∧ cprsize cuM24.prog = 8 := by decide +kernel
def cuM26 : Config := ⟨false, [0], [.H, .R 1, .H, .R 8, .H, .R 1, .H, .R 7, .Y, .Y, .R 1, .H, .R 2, .Y, .R 1, .Y, .R 3, .Y, .Y, .Y]⟩
theorem cuM26_shape : kernelArities cuM26.prog = [5, 5, 5, 6, 7] ∧ cprsize cuM26.prog = 9 := by decide +kernel
def cuM33 : Config := ⟨false, [0], [.H, .R 1, .H, .R 9, .H, .R 2, .H, .R 1, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 3, .Y, .Y, .Y, .Y]⟩
theorem cuM33_shape : kernelArities cuM33.prog = [5, 5, 5, 6, 6, 7] ∧ cprsize cuM33.prog = 10 := by decide +kernel
def cuM47 : Config := ⟨false, [10], [.H, .R 10, .H, .R 1, .H, .R 9, .Y, .R 1, .H, .R 2, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 3, .Y, .Y, .Y, .Y]⟩
theorem cuM47_shape : kernelArities cuM47.prog = [5, 5, 6, 6, 6, 7] ∧ cprsize cuM47.prog = 11 := by decide +kernel
def cuM59 : Config := ⟨false, [0], [.H, .R 1, .H, .R 10, .H, .R 10, .H, .R 3, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 2, .Y, .Y, .Y]⟩
theorem cuM59_shape : kernelArities cuM59.prog = [5, 5, 5, 6, 6, 6, 7] ∧ cprsize cuM59.prog = 11 := by decide +kernel
def cuM76 : Config := ⟨false, [0], [.H, .R 1, .H, .R 10, .H, .R 1, .H, .R 10, .Y, .R 1, .H, .R 3, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .R 3, .Y, .Y, .Y]⟩
theorem cuM76_shape : kernelArities cuM76.prog = [5, 5, 6, 6, 6, 6, 7] ∧ cprsize cuM76.prog = 12 := by decide +kernel
def cuM100 : Config := ⟨false, [0], [.H, .R 1, .H, .R 1, .H, .R 11, .H, .R 11, .H, .R 2, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 3, .Y, .Y, .Y, .Y]⟩
theorem cuM100_shape : kernelArities cuM100.prog = [5, 5, 6, 6, 6, 6, 6, 7] ∧ cprsize cuM100.prog = 12 := by decide +kernel
theorem cfW5_shape : kernelArities cfW5.prog = [5, 6, 6, 6, 6, 6] ∧ cprsize cfW5.prog = 10 := by decide +kernel

/-- The configurations of the Mayer-case proof. -/
def mayerUsed : List Config := [cuM1, cuM2, cuM8, cuM12, cuM24, cuM26, cuM33, cuM47, cuM59, cuM76, cuM100, cfW5]

end FourColor.WinnMayer

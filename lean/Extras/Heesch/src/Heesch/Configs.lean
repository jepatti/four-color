import WinnMayer.Configs

/-!
# Heesch 1972 (JCTB 13, Table 2): nineteen configurations whose vertices have degree 5 or 7

Described from scratch: kernel triangles and degrees transcribed from the table,
ring = free completion, construction programs found by a search.
`h*_shape` records, checked by the kernel, the kernel degrees and ring size each program builds.
-/

namespace FourColor.WinnMayer.Heesch

def hR1 : Config := ⟨false, [0],
  [.H, .R 5, .H, .R 2, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y]⟩
theorem hR1_shape : kernelArities hR1.prog = [5, 5, 5, 5] ∧ cprsize hR1.prog = 6 := by decide +kernel

def hR2 : Config := ⟨false, [0],
  [.H, .R 7, .H, .R 2, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .Y]⟩
theorem hR2_shape : kernelArities hR2.prog = [5, 5, 5, 5, 7] ∧ cprsize hR2.prog = 8 := by decide +kernel

def hR3 : Config := ⟨false, [1],
  [.H, .R 8, .H, .R 1, .H, .R 2, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .R 1, .Y, .Y, .Y]⟩
theorem hR3_shape : kernelArities hR3.prog = [5, 5, 5, 5, 7, 7] ∧ cprsize hR3.prog = 10 := by decide +kernel

def hR4 : Config := ⟨false, [0],
  [.H, .R 9, .H, .R 9, .H, .R 2, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y, .Y]⟩
theorem hR4_shape : kernelArities hR4.prog = [5, 5, 5, 5, 7, 7] ∧ cprsize hR4.prog = 10 := by decide +kernel

def hR5 : Config := ⟨false, [4],
  [.H, .R 1, .H, .R 11, .H, .R 2, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y, .Y, .Y]⟩
theorem hR5_shape : kernelArities hR5.prog = [5, 5, 5, 5, 5, 7, 7, 7] ∧ cprsize hR5.prog = 12 := by decide +kernel

def hR6 : Config := ⟨false, [4],
  [.H, .R 1, .H, .R 8, .H, .R 1, .Y, .H, .R 1, .H, .R 2, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 2, .Y, .Y, .Y, .R 1, .Y, .Y, .Y]⟩
theorem hR6_shape : kernelArities hR6.prog = [5, 5, 5, 5, 5, 7, 7, 7] ∧ cprsize hR6.prog = 11 := by decide +kernel

def hR7 : Config := ⟨false, [0],
  [.H, .R 1, .H, .R 9, .H, .R 1, .H, .R 8, .Y, .Y, .R 1, .H, .R 1, .H, .R 6, .Y, .Y, .R 1, .H, .R 2, .Y, .R 3, .Y, .Y, .Y]⟩
theorem hR7_shape : kernelArities hR7.prog = [5, 5, 5, 5, 5, 7, 7] ∧ cprsize hR7.prog = 10 := by decide +kernel

def hR8 : Config := ⟨false, [12, 18, 19, 21],
  [.H, .R 1, .H, .R 7, .H, .R 4, .H, .R 2, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y, .Y]⟩
theorem hR8_shape : kernelArities hR8.prog = [5, 5, 5, 5, 5, 7, 7, 7] ∧ cprsize hR8.prog = 12 := by decide +kernel

def hR9 : Config := ⟨false, [31],
  [.H, .R 10, .H, .R 1, .H, .R 9, .Y, .H, .R 1, .H, .R 2, .Y, .R 1, .Y, .H, .R 7, .H, .R 6, .Y, .R 1, .H, .R 3, .Y, .Y, .R 3, .Y, .Y, .Y]⟩
theorem hR9_shape : kernelArities hR9.prog = [5, 5, 5, 5, 5, 7, 7, 7] ∧ cprsize hR9.prog = 11 := by decide +kernel

def hR10 : Config := ⟨false, [4],
  [.H, .R 9, .H, .R 3, .H, .R 1, .H, .R 8, .H, .R 3, .Y, .H, .R 1, .H, .R 2, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y, .Y, .Y]⟩
theorem hR10_shape : kernelArities hR10.prog = [5, 5, 5, 5, 5, 7, 7, 7, 7] ∧ cprsize hR10.prog = 13 := by decide +kernel

def hR11 : Config := ⟨false, [0],
  [.H, .R 1, .H, .R 1, .H, .R 1, .H, .R 7, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .H, .R 1, .H, .R 2, .Y, .R 2, .H, .R 3, .Y, .Y, .Y, .R 1, .Y, .Y, .Y]⟩
theorem hR11_shape : kernelArities hR11.prog = [5, 5, 5, 5, 5, 7, 7, 7] ∧ cprsize hR11.prog = 12 := by decide +kernel

def hR12 : Config := ⟨false, [3],
  [.H, .R 1, .H, .R 1, .H, .R 11, .H, .R 1, .H, .R 11, .H, .R 11, .H, .R 3, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 3, .Y, .Y, .Y, .Y, .Y]⟩
theorem hR12_shape : kernelArities hR12.prog = [5, 5, 5, 5, 5, 7, 7, 7, 7] ∧ cprsize hR12.prog = 12 := by decide +kernel

def hR13 : Config := ⟨false, [17, 20, 26, 27],
  [.H, .R 13, .H, .R 2, .H, .R 1, .Y, .H, .R 1, .Y, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y, .Y, .Y]⟩
theorem hR13_shape : kernelArities hR13.prog = [5, 5, 5, 5, 5, 7, 7, 7, 7] ∧ cprsize hR13.prog = 14 := by decide +kernel

def hR14 : Config := ⟨false, [0],
  [.H, .R 11, .H, .R 1, .H, .R 11, .H, .R 2, .Y, .R 1, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y, .Y]⟩
theorem hR14_shape : kernelArities hR14.prog = [5, 5, 5, 5, 5, 7, 7, 7] ∧ cprsize hR14.prog = 12 := by decide +kernel

def hR15 : Config := ⟨false, [0],
  [.H, .R 7, .H, .R 12, .H, .R 12, .Y, .R 3, .H, .R 10, .H, .R 6, .H, .R 1, .H, .R 6, .H, .R 4, .Y, .R 10, .Y, .R 1, .Y, .R 6, .Y, .R 4, .H, .R 4, .H, .R 6, .Y, .R 1, .Y, .R 2, .H, .R 5, .Y, .Y, .R 3, .Y, .R 1, .Y]⟩
theorem hR15_shape : kernelArities hR15.prog = [5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7] ∧ cprsize hR15.prog = 13 := by decide +kernel

def hR16 : Config := ⟨false, [0],
  [.H, .R 1, .H, .R 1, .H, .R 1, .H, .R 8, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .H, .R 1, .H, .R 8, .Y, .Y, .R 1, .H, .R 1, .H, .R 3, .H, .R 3, .Y, .Y, .Y, .R 1, .Y, .Y, .Y]⟩
theorem hR16_shape : kernelArities hR16.prog = [5, 5, 5, 5, 5, 5, 7, 7, 7, 7] ∧ cprsize hR16.prog = 13 := by decide +kernel

def hR17 : Config := ⟨false, [0],
  [.H, .R 12, .H, .R 1, .H, .R 12, .H, .R 2, .Y, .R 1, .Y, .H, .R 9, .Y, .H, .R 1, .H, .R 2, .Y, .R 1, .Y, .H, .R 7, .H, .R 6, .Y, .R 1, .H, .R 3, .Y, .Y, .R 3, .Y, .Y, .Y]⟩
theorem hR17_shape : kernelArities hR17.prog = [5, 5, 5, 5, 5, 5, 7, 7, 7, 7] ∧ cprsize hR17.prog = 13 := by decide +kernel

def hR18 : Config := ⟨false, [0],
  [.H, .R 14, .H, .R 1, .H, .R 8, .H, .R 5, .Y, .H, .R 1, .H, .R 8, .H, .R 2, .H, .R 1, .Y, .R 1, .Y, .Y, .R 1, .H, .R 1, .H, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y, .Y, .Y]⟩
theorem hR18_shape : kernelArities hR18.prog = [5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7] ∧ cprsize hR18.prog = 15 := by decide +kernel

def hR19 : Config := ⟨false, [28],
  [.H, .R 1, .H, .R 7, .H, .R 1, .H, .R 4, .H, .R 1, .Y, .H, .R 1, .H, .R 8, .H, .R 2, .Y, .R 2, .Y, .Y, .R 1, .H, .R 1, .H, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y, .Y, .Y]⟩
theorem hR19_shape : kernelArities hR19.prog = [5, 5, 5, 5, 5, 5, 7, 7, 7, 7, 7, 7] ∧ cprsize hR19.prog = 15 := by decide +kernel

end FourColor.WinnMayer.Heesch

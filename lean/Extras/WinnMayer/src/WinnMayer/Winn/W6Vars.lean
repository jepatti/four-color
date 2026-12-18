import WinnMayer.Mayer.Used

/-! The wheel 6:556666 (hub 6; spokes 5, 5, 6, 6, 6, 6; ring 10), every kernel start edge. -/

namespace FourColor.WinnMayer

def cw6_0 : Config := ⟨false, [0], [.H, .R 1, .H, .R 1, .H, .R 7, .H, .R 2, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y]⟩
theorem cw6_0_shape : cprsize cw6_0.prog = 10 := by decide +kernel
def cw6_1 : Config := ⟨false, [0], [.H, .R 1, .H, .R 1, .H, .R 9, .H, .R 9, .H, .R 2, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 3, .Y, .Y, .Y, .Y]⟩
theorem cw6_1_shape : cprsize cw6_1.prog = 10 := by decide +kernel
def cw6_2 : Config := ⟨false, [0], [.H, .R 1, .H, .R 8, .H, .R 1, .H, .R 2, .H, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 2, .Y, .Y, .R 1, .Y, .Y, .Y, .Y]⟩
theorem cw6_2_shape : cprsize cw6_2.prog = 10 := by decide +kernel
def cw6_3 : Config := ⟨false, [0], [.H, .R 1, .H, .R 8, .H, .R 1, .H, .R 2, .Y, .R 1, .H, .R 1, .H, .R 1, .H, .R 1, .Y, .R 2, .Y, .Y, .R 1, .Y, .Y, .Y, .Y]⟩
theorem cw6_3_shape : cprsize cw6_3.prog = 10 := by decide +kernel
def cw6_4 : Config := ⟨false, [0], [.H, .R 1, .H, .R 8, .H, .R 1, .H, .R 2, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .H, .R 2, .Y, .Y, .R 1, .Y, .Y, .Y, .Y]⟩
theorem cw6_4_shape : cprsize cw6_4.prog = 10 := by decide +kernel
def cw6_5 : Config := ⟨false, [0], [.H, .R 1, .H, .R 8, .H, .R 1, .H, .R 2, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .H, .R 1, .Y, .R 1, .Y, .Y, .Y, .Y]⟩
theorem cw6_5_shape : cprsize cw6_5.prog = 10 := by decide +kernel
def cw6_6 : Config := ⟨false, [0], [.H, .R 1, .H, .R 8, .H, .R 1, .H, .R 8, .Y, .R 1, .H, .R 2, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 3, .Y, .Y, .Y, .Y]⟩
theorem cw6_6_shape : cprsize cw6_6.prog = 10 := by decide +kernel
def cw6_7 : Config := ⟨false, [0], [.H, .R 1, .H, .R 8, .H, .R 1, .H, .R 8, .Y, .R 1, .H, .R 3, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 3, .Y, .Y, .Y, .Y]⟩
theorem cw6_7_shape : cprsize cw6_7.prog = 10 := by decide +kernel
def cw6_8 : Config := ⟨false, [0], [.H, .R 1, .H, .R 8, .H, .R 1, .H, .R 8, .Y, .R 1, .H, .R 3, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 2, .Y, .Y, .Y]⟩
theorem cw6_8_shape : cprsize cw6_8.prog = 10 := by decide +kernel
def cw6_9 : Config := ⟨false, [0], [.H, .R 2, .H, .R 1, .H, .R 6, .H, .R 2, .Y, .R 1, .H, .R 1, .H, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y]⟩
theorem cw6_9_shape : cprsize cw6_9.prog = 10 := by decide +kernel
def cw6_10 : Config := ⟨false, [0], [.H, .R 2, .H, .R 1, .H, .R 6, .H, .R 2, .Y, .R 1, .H, .R 2, .Y, .H, .R 1, .Y, .H, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y]⟩
theorem cw6_10_shape : cprsize cw6_10.prog = 10 := by decide +kernel
def cw6_11 : Config := ⟨false, [0], [.H, .R 2, .H, .R 1, .H, .R 6, .H, .R 2, .Y, .R 1, .H, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .Y]⟩
theorem cw6_11_shape : cprsize cw6_11.prog = 10 := by decide +kernel
def cw6_12 : Config := ⟨false, [0], [.H, .R 9, .H, .R 2, .H, .R 7, .H, .R 2, .H, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .Y, .Y]⟩
theorem cw6_12_shape : cprsize cw6_12.prog = 10 := by decide +kernel
def cw6_13 : Config := ⟨false, [0], [.H, .R 9, .H, .R 9, .H, .R 9, .H, .R 2, .H, .R 1, .H, .R 1, .Y, .R 1, .Y, .H, .R 1, .Y, .R 1, .Y, .R 2, .Y, .Y, .Y, .Y]⟩
theorem cw6_13_shape : cprsize cw6_13.prog = 10 := by decide +kernel

def w6Vars : List Config := [cw6_0, cw6_1, cw6_2, cw6_3, cw6_4, cw6_5, cw6_6, cw6_7, cw6_8, cw6_9, cw6_10, cw6_11, cw6_12, cw6_13]

end FourColor.WinnMayer

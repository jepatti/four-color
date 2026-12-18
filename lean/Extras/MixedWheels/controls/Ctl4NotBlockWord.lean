import FourColorGeometry.MW.MWBlocks

/-! Control: the wheel 6 5 6 5 5 is not a block word. Its second hexagon starts at an odd ring position,
which the parity condition `BW` forbids. -/

open FourColor.MW

theorem ctl4_not_block_word : (Sp [false, true, false] false 1 % 2 == 0) = false := by decide +kernel

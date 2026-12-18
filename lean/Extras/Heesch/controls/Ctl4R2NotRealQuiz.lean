import Heesch.PairRad
import Heesch.Configs

open FourColor

/-! Control (must fail): R2 with a program whose quiz compiles to `noquiz` fails the real-quiz guard. -/

def r2old : Config := ⟨false, [0], [.H, .R 7, .H, .R 7, .H, .R 7, .H, .R 2, .H, .R 1, .Y, .R 1, .Y, .R 1, .Y, .R 2, .Y, .Y, .Y]⟩
theorem ctl_guard : [r2old].all (fun cf => decide (cfquiz cf).IsQuizR) = true := by decide +kernel

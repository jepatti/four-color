import Heesch.PairRad
import Heesch.Configs

open FourColor

/-! Control (must fail): a strip of eleven vertices (kernel diameter 5) fails the pairwise radius-two check. -/

def strip11 : CProg := [.H, .R 5, .H, .R 1, .H, .R 5, .H, .R 1, .H, .R 5, .H, .R 1, .H, .R 5, .H, .R 5, .H, .R 5, .H, .R 2, .H, .R 1, .Y, .R 2, .Y, .Y, .Y]
theorem ctl_pair : cpPairRad strip11 = true := by decide +kernel

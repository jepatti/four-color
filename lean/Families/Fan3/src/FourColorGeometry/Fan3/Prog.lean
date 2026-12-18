import FourColor.Bulk.Reducible

/-!
# The construction program of the n − 3 fan

A face of arity `n` with `n - 3` consecutive pentagon neighbours, as ONE construction program `fan3Prog n`,
with a one-edge contract (`cfFan3 n`).
-/

namespace FourColor

/-- The construction program of the n − 3 fan.  The n − 2 fan of
`Fan/FanProg.lean` is `[.H, .R 1] ++ fan3Prog n`. -/
def fan3Prog (n : ℕ) : CProg :=
  [.H, .R 2, .H, .R n, .Y, .R (n - 2), .H, .R 1, .Y, .R (n - 2)] ++
  (List.replicate (n - 5) [CpStep.H, .R (n - 2)]).flatten ++
  [.Y, .R (n - 4)] ++ List.replicate (n - 4) CpStep.Y

/-- The n − 3 fan with its one-edge contract. -/
def cfFan3 (n : ℕ) : Config := ⟨true, [6], fan3Prog n⟩

end FourColor

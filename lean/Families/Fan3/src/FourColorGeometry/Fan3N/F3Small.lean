import FourColorGeometry.Fan3N.F3Legal
import FourColorGeometry.Fan3.Fan3

/-! # The n − 3 fan for hub degrees 6 to 11 (RSST configurations 2, 24, 324, 567, 622, 633)

Embeddability of `fan3N n` holds for every `n` (`embeddable_fan3`); C-reducibility for `6 ≤ n ≤ 11` is
`cfReducible_fan3` (six port bulk certificates, one-edge contract).  The configuration map depends only on
the program, so the two contract lists do not interact. -/

namespace FourColor
open Hypermap

theorem fan3Prog_eq (n : ℕ) : fan3Prog n = fan3N n := rfl

/-- **The n − 3 fan with hub degree `m + 6 ≤ 11` does not embed in a minimal counter-example.** -/
theorem not_embed_fan3_small (m : ℕ) (hm : m ≤ 5)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfFan3N m)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfFan3N m)).map Gm h
      {z | (cfmap (cfFan3N m)).map.Kernel (cfring (cfFan3N m)) z}) : False :=
  not_embed_reducible (embeddable_fan3 m) hmin hpre (cfReducible_fan3 (n := m + 6) (by omega) (by omega))

end FourColor


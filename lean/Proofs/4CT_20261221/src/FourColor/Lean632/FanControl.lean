import FourColor.Lean632.FanCore

/-!
# Controls for the fan core

The n = 7 ring coloring `h_2, r_0, .., r_5, h_1 = c2, c1, c2, c1, 0, c2, 0, c3` (level 2:
`r_0 = r_2`, `h_1` the fourth color) is cc*-compatible but does not extend, so `fan_core` really
needs the two Kempe swaps for it; and `fan_core` puts its trace in the co-closure.
-/

namespace FourColor
namespace Fan

open Color

def φ7 : ℕ → Color
  | 0 => c2 | 1 => c1 | 2 => c2 | 3 => c1 | 4 => 0 | 5 => c2 | 6 => 0 | 7 => c3 | _ => c2

theorem compat_φ7 : Compat 2 φ7 :=
  ⟨rfl, by decide, rfl, by decide, by decide, by decide⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem not_ext_φ7 : ¬ Ext 2 φ7 := by
  rintro ⟨c, v, hc0, hc7, hv, hvv, hv1, hv5⟩
  have hc0' : c ≠ c2 := hc0
  have hc7' : c ≠ c3 := hc7
  have h1 := hv 1 le_rfl (by omega); have h2 := hv 2 (by omega) (by omega)
  have h3 := hv 3 (by omega) (by omega); have h4 := hv 4 (by omega) (by omega)
  have h5 := hv 5 (by omega) (by omega)
  have e1 := hvv 1 le_rfl (by omega); have e2 := hvv 2 (by omega) (by omega)
  have e3 := hvv 3 (by omega) (by omega); have e4 := hvv 4 (by omega) (by omega)
  simp only [φ7] at h1 h2 h3 h4 h5 hv1 hv5
  generalize v 1 = v1 at *; generalize v 2 = v2 at *; generalize v 3 = v3 at *
  generalize v 4 = v4 at *; generalize v 5 = v5 at *
  clear hv hvv hc0 hc7
  revert c v1 v2 v3 v4 v5
  decide

theorem coclosure_φ7 : KempeCoclosure (ExtT 2) (fanTrace 2 φ7) := fan_core (by omega) compat_φ7

end Fan
end FourColor

-- Modified copy of FourColor/Complete.lean from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Main
import FourColor.Present5
import FourColor.Present6
import FourColor.Present7
import FourColor.Present8
import FourColor.Present9
import FourColor.Present10
import FourColor.Present11
import FourColor.Reduce.Kept

/-!
# The four color theorem

`Main.lean` proves the theorem from eight computational facts: that every one of
the 633 configurations is reducible, and that each of the seven hub arities five
to eleven is excluded by its presentation.  This file discharges all eight and
states the theorem outright.

Nothing here is mathematics.  Each hypothesis is supplied by a module whose
content is a kernel computation:

* `reducible_all` chains the per-configuration reducibility certificates;
* `exclude5` … `exclude11` are the seven presentation scripts.

The reducibility side arrives as `reducible_all : ReducibleInRange 0 633 theConfigs`
from `FourColor.Reduce.All`; `theConfigs_length` turns that into `Reducibility`.
-/

namespace FourColor

/-- Every kept configuration is reducible. -/
theorem reducibility : Reducibility :=
  reducibility_of_kept kept_reducible

/-- **The four color theorem.**  Every planar map can be four-colored. -/
theorem fourColorTheorem : FourColorTheorem :=
  fourColorTheorem_of_checks reducibility
    exclude5 exclude6 exclude7 exclude8 exclude9 exclude10 exclude11

end FourColor

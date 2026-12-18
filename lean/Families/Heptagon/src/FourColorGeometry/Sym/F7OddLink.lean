import FourColorGeometry.Sym.F7OAll
import FourColorGeometry.Sym.F7Cover.Data
/-! The joined odd heptagon proof (`F7OAll.H`, built from the odd search record by the Lean generators) gives exactly the
statement used by `F7Link.F7Odd`: `F7OCover.VallJ` is `F7Cover.Vall` (same edges, start and accepting states). -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace FourColor.Sym.F7OddLink
open FourColor Color FourColor.Sym
theorem vall_eq : F7Cover.Vall = F7OCover.VallJ := rfl
/-- **Odd heptagon, every odd hub degree.** -/
theorem f7_coclosure : ∀ et, WordTr F7Cover.Vall et → KempeCoclosure (GoodTr G0F7.V0) et := by
  rw [vall_eq]; exact F7OAll.H
end FourColor.Sym.F7OddLink

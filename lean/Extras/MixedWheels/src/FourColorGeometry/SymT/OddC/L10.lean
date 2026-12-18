import FourColorGeometry.SymT.OddC.C10
import FourColorGeometry.SymT.OddStep
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
set_option linter.all false
namespace FourColor.SymT.OddC.C10
open FourColor Color FourColor.SymT FourColor.SymT.Odd
def glab (k : ℕ) : ℕ × Color := GLab.getD k (0, c0)
def wlab (k : ℕ) : ℕ × Color := WLab.getD k (0, c0)
theorem gLabOK : LabOK 0 (fun s c t s' => gstepB 10 s c t s' = true) (fun s => gaccB s = true) G Gs Gfin glab :=
  labOK_of 0 (gstepB 10) gaccB (by decide +kernel)
theorem wLabCompl : LabCompl 0 (cstepR 10) (fun k => k == 1) W Ws Wfin Widx wlab :=
  labCompl_of 0 (cstepR 10) (fun k => k == 1) (by decide +kernel)
theorem G_c0 : ∀ t, G c0 t = .nil := by intro t; cases t <;> rfl
noncomputable def cert : ClsCert 10 := ⟨W, G, Ws, Wfin, Gs, Gfin, Widx, wlab, glab, step, gLabOK, wLabCompl, G_c0⟩
end FourColor.SymT.OddC.C10

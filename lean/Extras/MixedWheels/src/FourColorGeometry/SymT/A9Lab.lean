import FourColorGeometry.SymT.A9C

/-! # Label checks for the generated A9 automata (kernel-evaluated) -/

namespace FourColor
namespace SymT
namespace A9C

open Color

def glab (i : ℕ) : Option US × Color := GLab.getD i (none, c0)
def wlab (i : ℕ) : WS × Color := WLab.getD i (WS.s0, c0)

theorem gLabOK : LabOK none (fun s c t s' => ustepB s c t s' = true) (fun s => uaccB s = true) G Gs 9 glab :=
  labOK_of none ustepB uaccB (by decide +kernel)

theorem wLabCompl : LabCompl WS.s0 wstepA (waccA true) W Ws 1 Widx wlab :=
  labCompl_of WS.s0 wstepA (waccA true) (by decide +kernel)

theorem G_c0 : ∀ t, G c0 t = .nil := by intro t; cases t <;> rfl

end A9C
end SymT
end FourColor

import FourColor.Bulk.Reducible
import FourColor.Bulk.Lit
import WinnMayer.Mayer.Used
import GenBulkCmd

/-! Configuration `cuM100` is reducible: bulk certificate computed while this file is built
(`bulk_planes`), every check below is one kernel computation. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor.WinnMayer.Mayer.RedM100
open Bulk

def cf : Config := cuM100

bulk_planes cf

def H : List ℕ := minPerm m R

theorem hcf : cprsize cf.prog = m + 1 := by decide +kernel
theorem hH : H = minPerm m R := rfl
theorem hgood : goodCheck m R cf.prog = true := by decide +kernel
theorem hchoice : choiceCheck m R C = true := by decide +kernel
theorem hctr : contractCheck cf m R = true := by decide +kernel
theorem hpairs : allPairs m R H C = true := by decide +kernel

theorem cred : CfReducible cuM100 :=
  cfReducible_of_bulkChecks cf m hcf R H C (by rw [hH, length_minPerm]) (by decide) hH hgood hchoice hpairs hctr

end FourColor.WinnMayer.Mayer.RedM100

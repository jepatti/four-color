import FourColor.Bulk.Reducible
import FourColor.Bulk.Lit
import WinnMayer.L2.Configs
import GenBulkCmd

/-! Configuration `cfG` is D-reducible: bulk certificate computed while this file is
built (`bulk_planes`, the port's bulk-certificate generator rebuilt in Lean), every
check below is one kernel computation. -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace FourColor.WinnMayer.L2.RedG
open Bulk

def cf : Config := cfG

bulk_planes cf

def H : List ℕ := minPerm m R

theorem hcf : cprsize cf.prog = m + 1 := by decide +kernel
theorem hH : H = minPerm m R := rfl
theorem hgood : goodCheck m R cf.prog = true := by decide +kernel
theorem hchoice : choiceCheck m R C = true := by decide +kernel
theorem hctr : contractCheck cf m R = true := by decide +kernel
theorem hpairs : allPairs m R H C = true := by decide +kernel

theorem cred : CfReducible cfG :=
  cfReducible_of_bulkChecks cf m hcf R H C (by rw [hH, length_minPerm]) (by decide) hH hgood hchoice hpairs hctr

end FourColor.WinnMayer.L2.RedG

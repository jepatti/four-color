import FourColorGeometry.Flip.FanEvenAllN
namespace FourColor
/-- NEGATIVE CONTROL: must FAIL to compile (decide evaluates the claim to false). -/
-- contract compiler must reject cc* for n = 7 with edge 3 added (the real cc* = [1,2,6,9,16,21] compiles)
theorem ctl_contract : (let c : Config := ⟨false, [1, 2, 3, 6, 9, 16, 21], fanProg 7⟩
    cfctr c.prog (List.replicate (cprsize c.prog) false) (cfcontractMask c)).isSome = true := by decide

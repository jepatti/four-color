import FourColorGeometry.MW.MWSpider

/-! Control: without the exemption for hexagons the contract of the wheel 6 6 55 6 55 does not pass the
lift check. -/

open FourColor FourColor.MW

def ctlCf : Config := cfMW [true, false, false, true, false] false

theorem ctl3_no_exemptions : liftCheckB5X ctlCf (adjRows ctlCf.prog) (nearMatrix5 (cprsize ctlCf.prog) (cprsize ctlCf.prog + cpksize ctlCf.prog) (adjRows ctlCf.prog)) [] = false := by decide +kernel

import FourColorGeometry.MW.MWWinn

/-! Control: the quiz tree of the 6^6 wheel does not accept an arbitrary hexagon. -/

open FourColor FourColor.Hypermap FourColor.WinnMayer FourColor.MW

theorem ctl1_free_hexagon : redpart w66QuizTree (Part.free 6) = false := by decide +kernel

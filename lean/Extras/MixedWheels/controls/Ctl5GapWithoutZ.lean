import FourColorGeometry.PG.PGOddB

/-! Control: without the second part of the odd gap-wheel contract (the path from the gap face through
the last pentagon to the ring face `r_{j+1}`), the extension used by `not_embed_pg_odd_all` is not a proper
coloring: at hub degree 5 it fails on a ring coloring with `r_{j+1}` colored differently from the gap face. -/

open FourColor FourColor.PG FourColor.StromquistPort Color

theorem ctl5_gap_without_z :
    (cpE (pgProg 2)).all (fun e =>
      colE2 2 (fun x => [c3, c2, c3, c2, c1, c2].getD x c0) c2 e.1 !=
      colE2 2 (fun x => [c3, c2, c3, c2, c1, c2].getD x c0) c2 e.2) = false := by decide +kernel

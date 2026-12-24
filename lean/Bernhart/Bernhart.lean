module

public import Bernhart.TwoRuns
public import Bernhart.OneRun
public import Bernhart.HexWheels

/-!
# Hubs whose neighbors are pentagons and hexagons

Bernhart's conjecture says which hubs with only pentagons and hexagons round them are reducible. Proved here, each for every number of neighbors that the
statement allows:

* `long_runs`, `one_pentagon`, `one_hexagon`: an even hub with exactly two odd runs of pentagons (`Bernhart/TwoRuns.lean`);
* `long_one_one`, `long_three_one`: the hubs `6 5 6 5 6 5 … 5` and `6 5 5 5 6 5 6 5 … 5` (`Bernhart/OneRun.lean`);

and for one number of neighbors each: `seven_hexagons`, `nine_hexagons` (`Bernhart/HexWheels.lean`).
-/

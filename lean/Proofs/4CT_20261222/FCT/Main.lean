module

public import FCT.P633.Main
public import FCT.P600.Main
public import FCT.P542.Main
public import FCT.P542.Native

/-!
# The four color theorem, four times

All four proofs have the same steps and differ in two short lists, the configurations and the way charge moves:

* `FCT.P633.fourColor`: the 633 configurations and 32 rules of Robertson, Sanders, Seymour and Thomas;
* `FCT.P600.fourColor`: 600 configurations, thanks to more ways to prove one reducible;
* `FCT.P542.fourColor`: 542 configurations, with the share rule written out as further rules;
* `FCT.P542.fourColor_native`: the same, with the share rule as a second round for overcharged countries.

Each comes for combinatorial maps, for planar graphs (`…_graph`) and for countries in the real plane (`…_plane`).
-/

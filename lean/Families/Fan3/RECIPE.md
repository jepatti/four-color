# Fan3: the n−3 fan, every hub degree n ≥ 6

**Root module** `FourColorGeometry.Fan3N.F3All`. **Theorem** `FourColor.not_embed_fan3_allN {n} (6 ≤ n) {cf} (cf.prog = fan3N n)`:
a hub of degree n with n − 3 consecutive degree-5 neighbours never embeds in a minimal counterexample (any contract list).
Hubs 6-11 have their own fixed-size certificates on `cfFan3 n` (`Fan3/S6..S11.lean`); they are RSST 2, 24, 324, 567, 622, 633
(`cfFan3_6..11` by rfl, in the optional cross-reference `Fan3/RSST.lean`, not imported by the proof). Status: LEAN-PROVEN.

**Expected axioms** (`build.sh` step 5 prints them and stops if the line differs):
```
'FourColor.not_embed_fan3_allN' depends on axioms: [propext, Classical.choice, Quot.sound]
```
**Negative controls** (`controls/`, both parities): FanECtlAcc/FanOCtlAcc (drop the first class: `ckAcc ks.tail` = false),
FanECtlCover/FanOCtlCover (only level-0 classes in K: cover = false), Fan3CtlSmall, Fan3ShapeCtl. Each file proves its
mutated checks are false; `build.sh` also states the same claims as true and requires each to fail, with `decide`
evaluating it to false.

## Contents
- `src/`: hand-written Lean. n−3-fan specific: `FourColorGeometry/Fan3N/*` (legality, graph link, compat, word automata,
  final theorems), `Fan3/*` and `Sym/G0FanSound.lean`. The rest is the shared library (H6, F7, Fan, Sym core, Lean632
  subset) also used by the HexTail and Heptagon proofs.
- `generators/`: the Lean generators (`Gen*.lean`, compiled to native code; `WriteStubs.lean` writes the stub modules)
  and `build_fan3.py` (module DAG scheduler only).
- `records/`: `landing_0.txt`, `landing_1.txt` (search hints, checked against `records.md5`).
- `PORT_MD5.txt`: the port files imported (incl. FourColor.Bulk.{Lit,Reducible}, Configurations).

## Build
`bash build.sh [JOBS] [WORKDIR]`: uses the port snapshot in `upstream/lean-port`, writes the stubs, builds the root, checks
the axioms and runs the controls (see `README.md`). No generated Lean is committed.

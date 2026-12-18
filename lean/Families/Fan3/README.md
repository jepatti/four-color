# n−3 fan: every hub degree n ≥ 6 (Lean)

**Root theorem:** `FourColor.not_embed_fan3_allN` (module `FourColorGeometry.Fan3N.F3All`): for every hub degree
n ≥ 6, the n−3 fan does not embed in a minimal counterexample.
**Axioms:** `[propext, Classical.choice, Quot.sound]` (no `native_decide`, no `sorry`).

## Build

```
bash build.sh [JOBS] [WORKDIR]
```

Needs elan (Lean v4.34.0-rc2), git, python3 (only for the module scheduler) and network access for the Mathlib cache;
the port is the snapshot in `upstream/lean-port` (corun1024/4ct @ 3db71e0). JOBS defaults to 3; allow about 7 GB of RAM per job.
Measured (clean build on a 14-core laptop, 2 jobs): 344 modules, 1.03 module-hours, 34.8 minutes wall, peak 6.5 GB
resident (`H6NoLift`, about 4.6 GB private), build output 801 MB. The script:

1. sets up a lake project with pinned Mathlib and the port, and compiles the generator libraries in `generators/`
   (`Gen*.lean`) to native code;
2. checks the search records in `records/` against `records.md5`;
3. runs the class-round search and writes small stub modules (`generators/WriteStubs.lean`, about 2 minutes);
4. builds every module of `FourColorGeometry.Fan3N.F3All`;
5. checks the axioms of the root theorem;
6. compiles each file in `controls/` (each proves its mutated checks are false), then the same claims stated as true,
   each of which must fail with `decide` evaluating it to false;
7. compiles the optional RSST cross-reference `Fan3/RSST.lean`.

**Shape:** `Fan3N/F3Shape.lean` reads off each member's map (not its program) the ring size `n + 1`, `n − 2` kernel faces
and a hub with `n` sides whose neighbours going round are 3 ring vertices then `n − 3` pentagons; `Fan3Shape.shape`
proves it for `fan3N n` and `fan3Prog n`, hubs 6 to 20 (`controls/Fan3ShapeCtl.lean`: wrong shapes are refuted).
**Every hub size:** `Fan3N/F3ShapeN.lean` (step 8 of `build.sh`) proves the same shape for every `n ≥ 6`
(`F3ShapeN.fan3_shape_allN`, closed form in `m = n − 6`): ring size `n + 1`, `n − 2` kernel faces, and `Shape.HubLink` for
the hub `m + 7`: `n` sides; neighbours exactly ring `2, 1, 0`, then pentagons `m + 8, 2m + 10, 2m + 9, …, m + 9` in that
order round it; two neighbours adjacent exactly when next to each other (no chord); labels `0, 0, 0, 5, …, 5`. Controls
`ctl_run`, `ctl_deg`, `ctl_chord` (every size). The
cross-reference also scans all 633 configurations for this shape and finds exactly RSST 2, 24, 324, 567, 622, 633.

## What is in git

- `src/`: hand-written Lean (the graph side, legality, the ring-trace link, the sparse certificate checker and its
  soundness proof). Seven short files call generators: `Fan3/S6.lean` … `Fan3/S11.lean` (`bulk_planes` computes the fixed-size
  certificate of `cfFan3 n`, hubs 6 to 11, from the family's own program `fan3Prog n`) and `Sym/G0H6.lean`
  (`g0h6_module` builds an extension automaton shared with the hexagon-tail proof). Nothing in the proof imports the
  port's configuration list; `Fan3/RSST.lean` is an optional cross-reference (hubs 6 to 11 are RSST 2, 24, 324, 567,
  622, 633, by `rfl`), compiled in step 7 of `build.sh` but not imported by the proof.
- `records/`: the only search output in git (5.5 KB): `landing_0.txt`, `landing_1.txt`, the 104 + 272 "landing"
  classes (word classes that Kempe chains from the reducer classes land in) for even and odd hub degree. They came
  from an earlier fixed-n search; they are hints only: a wrong or missing key can only make the build fail, never prove something false.
- `generators/`: the generators, written in Lean. While a stub module is elaborated, its command rebuilds the step's
  automata, runs the Kempe solver (`GenKempe.lean`) to find the step's certificate, and builds the module's
  definitions (automata, certificate trees, joined coverage lists); the kernel then checks them. Before that,
  `WriteStubs` runs the class-round search (`GenRounds.lean`): every reducer class (a fixed enumeration) and landing
  class is tried in rounds against the classes won in earlier rounds, which fixes each class's round and Kempe split. The generators are
  not trusted: a wrong record or a generator bug can only make a check fail.

No generated Lean or certificate is committed. The generated modules (about 93 MB as text) exist only inside the build.

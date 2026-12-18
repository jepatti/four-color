# Hexagon tail: every hub degree n ≥ 6 (Lean)

**Root theorem:** `FourColor.not_embed_h6_from6` (module `FourColorGeometry.H6.H6AllN`): for every hub degree n ≥ 6,
the hexagon-tail member `h6U n` does not embed in a minimal counterexample. `h6U n` (`H6/Uniform.lean`) is ONE program
for every hub, hub 6 included; `h6U_eq` proves it equals the all-n program `h6Prog (n - 7)` for n ≥ 7.
**Shape:** `H6/Shape.lean` reads off each member's map (not its program) the ring size `n + 2`, `n` kernel faces, a hub
with `n` sides whose neighbours going round are 3 ring vertices, a hexagon and `n − 4` pentagons, and the hexagon's own
run; `H6Shape.shape` proves it by `decide` for hubs 6 to 20 (`controls/H6ShapeCtl.lean`: wrong shapes are refuted).
**RSST:** the members at n = 6..9 are RSST 8, 38, 344, 583. The optional cross-reference `H6/RSST.lean` (step 7 of
`build.sh`, not imported by the proof) scans all 633 configurations for the shape and finds exactly those four.
**Axioms:** `[propext, Classical.choice, Quot.sound]` (no `native_decide`, no `sorry`).

**Every hub size (shape):** `H6/H6ShapeA`, `H6ShapeB`, `H6ShapeN` (step 8 of `build.sh`) prove the drawn shape for every
`n ≥ 6` (`H6ShapeN.h6_shape_allN`; hubs 6, 7, 8 by `decide` through `Shape.hubLinkB`, proved sound; `n ≥ 9` for all `n` from
the edge list of `h6Prog`): ring size `n + 2`, `n` kernel faces; `Shape.HubLink` for the hub (`n` sides; going round, three
ring faces, a hexagon, `n − 4` pentagons; two neighbours adjacent exactly when next to each other, so no chord) and for the
hexagon (three ring faces, another hexagon, a pentagon, the hub). Controls `ctl_run`, `ctl_hex`, `ctl_chord` (every size).

## Build

```
bash build.sh [JOBS] [WORKDIR]
```

Needs elan (Lean v4.34.0-rc2), git, python3 (only for the module scheduler and the record checksum) and network
access for the Mathlib cache; the port is the snapshot in `upstream/lean-port` (corun1024/4ct @ 3db71e0). JOBS defaults to 3; allow about 7 GB of RAM
per job. Two modules (`H6EKF`, `H6OKF`) are built alone.
Measured (clean build on a 14-core laptop): 361 modules, 3.13 module-hours, peak 10.6 GB (`H6OKF`), build output 1.3 GB. The script:

1. sets up a lake project with pinned Mathlib and the port, and compiles the generator libraries in `generators/`
   (`Gen*.lean`) to native code;
2. checks the search records in `records/` against `records.md5`;
3. writes small stub modules (`generators/WriteStubs.lean`);
4. builds every module of `FourColorGeometry.H6.H6AllN`;
5. checks the axioms of the root theorem;
6. compiles each file in `controls/` (each proves its mutated checks are false), then the same claims stated as true,
   each of which must fail with `decide` evaluating it to false;
7. compiles the optional RSST cross-reference `H6/RSST.lean`.

## What is in git

- `src/`: hand-written Lean (the graph side, legality, the ring-trace link, the certificate checkers and their
  soundness proofs, the assembly for every n). The small hub degrees n = 6, 7, 8, 9 are proved in this folder
  (`H6/Small/H6U6`, `H6S7..9`; hub 6 is certified on `h6U 6`, not on a copy of RSST 8): their bulk certificates are rebuilt by `bulk_planes` while those files are elaborated. Nothing
  here uses the port's list of reducible configurations or its Four Color Theorem; only its library.
- `records/`: the only search output in git (28.5 KB): `h6_0.txt`, `h6_1.txt`, one line per word class
  (`level split cap key`) for even and odd hub degree. They are hints only: every certificate is found again by the
  Kempe solver (`generators/GenKempe.lean`) and checked by the kernel, so a wrong record can only make the build fail.
- `generators/`: the generators, written in Lean (and `build_dag.py`, the module scheduler). The generators are not
  trusted: a generator bug can only make a check fail.

No generated Lean or certificate is committed. The generated modules exist only inside the build.

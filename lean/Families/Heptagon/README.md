# Heptagon family F7: every hub degree n ≥ 5 (Lean)

**Root theorem:** `FourColor.F7Low.heptagon_family_f7G : ∀ n, 5 ≤ n → NotEmbedP (f7G n)` (module `F7Family`): one
program `f7G n` for every hub degree `n ≥ 5` (`F7Low/Nested.lean`: a fixed head, one block per extra pentagon, a fixed
core of 14 steps). Hubs 5, 6, 7: own bulk certificates on `f7G 5/6/7` (`F7Low/G5..G7.lean`, contract `[0]`). Hubs
`n ≥ 8`: `f7G_iso` (`F7Low/NestedIso.lean`) shows that the map of `f7G n` is pointed-isomorphic to that of
`f7Prog (n − 8)`, and non-embedding moves across the isomorphism (`PIso.notEmbed`); `f7Prog` is proved for odd hubs
(`not_embed_f7`) and even hubs (`not_embed_f7_even_all`). The module also keeps the earlier form
`heptagon_family : ∀ n, 5 ≤ n → NotEmbedP (f7At n)`, used internally: `f7At 5/6/7` are `f7Low5/6/7` (`F7Low/Members.lean`,
own certificates `F7Low/S5..S7.lean`) and `f7At n = f7Prog (n − 8)` for `n ≥ 8`. Nothing in the proof imports the
port's configuration list. Optional cross-reference (step 7 of `build.sh`, not imported by the proof): the members at
n = 5..8 are RSST 24, 27, 113, 405 (`F7Low/RSST.lean` checks the `f7Low` programs by `rfl` and scans all 633
configurations for the F7 shape, finding exactly those four).
**Why hubs 5-7 are written out:** `f7Prog j` ends in the fixed tail `f7Tail`, which already has ring size 11; no step
shrinks the ring, so no program ending in `f7Tail` has the ring sizes 8, 9, 10 of hubs 5, 6, 7 (`F7Low.f7Low_not_tail`).
**Shape:** `F7Low/Shape.lean` reads off each member's map (not its program) the ring size `n + 3`, `n` kernel faces, a hub
with `n` sides whose neighbours going round are 3 ring vertices, the heptagon and `n − 4` pentagons, and the heptagon's
run (3 ring vertices, the hub, 3 pentagons). `F7Low.f7At_shape` proves it for `f7At n`, hubs 5 to 20, so the written-out
members and the `f7Prog` members have the same shape (`controls/F7ShapeCtl.lean`: wrong shapes are refuted).
**Axioms:** `[propext, Classical.choice, Quot.sound]` (no `native_decide`, no `sorry`).
**Universe:** `NotEmbedP` quantifies over minimal counterexamples with darts in `Dm : Type`, where the fan families use
`Type*`. This is a universe restriction only.

**Status:** LEAN-PROVEN: `build.sh` checks that the root theorem depends on exactly the three standard axioms, and each
negative control fails as required (its mutated checks evaluate to false). Measured (clean build on a 14-core
laptop): 1,377 modules, 0 failed, 34.4 module-hours, peak 13.8 GB, build output 4.1 GB; all 7 controls fail as required.
Modules matching `KF`, `F7E<i>.Tree` and `F7E<i>J` run alone (default `HEAVY` in build.sh), so about 15 GB of RAM is enough.
The one oversized step (865-row forward table) is checked in 20-row chunks joined by `FwdChunk.lean`.

## Build

```
bash build.sh [JOBS] [WORKDIR]
```

Needs elan (Lean v4.34.0-rc2), git, python3 (for the module scheduler, the record checksum and `generators/gen_nat.py`, which writes
`Shape/N1`, `N2` and `Fin`; the root imports them and the kernel checks them like every other module) and network access
for the Mathlib cache; the port is the snapshot in `upstream/lean-port` (corun1024/4ct @ 3db71e0). Allow about 7 GB of RAM per job. The script:

1. sets up a lake project with pinned Mathlib and the port, and compiles the generator libraries in `generators/`
   (`Gen*.lean`) to native code;
2. checks the search records in `records/` against `records.md5`;
3. writes small stub modules (`generators/WriteStubs.lean`); the even half reruns every step's target ladder and Kempe
   search here; `generators/gen_nat.py` writes the three isomorphism modules `Shape/N2`, `N1`, `Fin`;
4. builds every module of `F7Family` (`ROOT=FourColorGeometry.F7Kempe.F7Join` builds the odd hubs only);
5. checks the axioms of the root theorem;
6. compiles each file in `controls/` (each proves its mutated checks are false), then the same claims stated as true,
   each of which must fail with `decide` evaluating it to false (`F7GCtlCtr`: no contract, a contract on a missing
   edge, all planes full, all planes zero, for `f7G 5/6/7`);
7. compiles the optional RSST cross-reference `F7Low/RSST.lean`;
8. proves the drawn shape for every hub degree `n ≥ 5` (`F7Low/ShapeA`, `ShapeB`, `ShapeN`, `ShapeAt`;
   `F7Low.f7At_shape_allN`): ring size `n + 3`, `n` kernel faces; `Shape.HubLink` for the hub (`n` sides; going round,
   three ring faces, the heptagon, `n − 4` pentagons; two neighbours adjacent exactly when next to each other, so no
   chord) and for the heptagon (three ring faces, the hub, three pentagons). `n ≥ 8` for all `n` from the edge list of
   `f7Prog` (`F7ShapeN.f7Prog_shape`); hubs 5, 6, 7 by `decide` through `Shape.hubLinkB` (proved sound). Controls
   `ctl_run`, `ctl_hep`, `ctl_chord` (every size). The old `F7Low.Shape` (hubs 5..20 by `decide`) is kept.
9. recompiles the nested program `f7G` and its link to `f7Prog` on their own and checks the axioms of
   `heptagon_nested_all` (every hub for `f7G`, given the even step; usable with `ROOT=FourColorGeometry.F7Kempe.F7Join`):
   `F7Low/Nested` (`f7G n`: a fixed head, one block of `f7Prog` per extra pentagon, a fixed core of 14 steps; F7
   shape at hubs 5..20 by `decide`, control `ctl_f7G`) and `F7Low/NestedIso` (`f7G_iso`: the maps of `f7G (j + 8)`
   and `f7Prog j` are isomorphic as pointed maps, ring order kept, for every `j`; `f7G_notEmbed`; and
   `heptagon_nested`), `F7Low/G5..G7` (`f7G_low`) and `F7Low/NestedLow` (`heptagon_nested_all`).
   Tools: `Shape/StepIso` (`PIso`, a pointed isomorphism; every step lifts one: `PIso.append`), `Shape/IsoEmbed`
   (`PIso.notEmbed`), `Shape/RingIso` (`PIso.ofRing`: ring list, edges and the nodes off the ring are enough),
   `Shape/StepTrace`, `Shape/FarYY`, `Shape/StepH`, `Shape/MkSteps` (what each step does to the ring list and to the
   darts that leave the ring). Three generated modules carry the isomorphisms themselves (`generators/gen_nat.py`
   writes them, the kernel checks them): `Shape/N2` and `Shape/N1` (two identities between program fragments, on
   top of any map) and `Shape/Fin` (one finite isomorphism on the base map).
   **The shape of `f7G n` for every `n ≥ 5`** (`F7Low/F7GShapeN`, `f7G_shape_allN`, the same statement as
   `f7At_shape_allN`): hubs 5, 6, 7 by `decide` through `Shape.hubLinkB`; hubs `n ≥ 8` from `f7Prog_shape` through
   `f7G_iso`, because a hub link passes along any pointed isomorphism (`Shape/LinkIso`, `hubLink_iso`: face names are
   matched by the faces they name; ring faces, kernel arities and adjacency are kept). Control `ctl_f7G_hep`: a
   heptagon of `f7G (j + 8)` with a neighbour of `j + 9` sides is refuted through the same transfer.
   `f7G_shape` (hubs 5..20 by `decide`) is kept as an independent check.

## What is in git

- `src/`: hand-written Lean (graph side, legality, ring-trace link, certificate checkers and their soundness proofs,
  hubs 5-7 and even hubs 8/10/12 by fixed-size certificates, assembly for every n; `F7Kempe/`: the F7 Kempe link
  (rows, colors, compatibility, coclosure, joins); `F7Even/`: even hubs; `F7Link/`: the two parities' links).
- `records/`: the only search output in git: `f7_1.txt` (odd, 13 KB, one line per class) and `f7_0.txt` (even, 0.8 MB,
  one line per part: level, split, tail, codes). Even parts are grouped by the target they win against (1,813 parts ->
  123 steps). Records are hints only: every certificate is found again by the Kempe solver (`generators/GenKempe.lean`)
  and checked by the kernel, so a wrong record can only make the build fail.
- `generators/`: the generators, written in Lean (and `build_dag.py`, the module scheduler, and `gen_nat.py`, which
  writes the three isomorphism modules of step 3). They are not trusted.

No generated Lean or certificate is committed.

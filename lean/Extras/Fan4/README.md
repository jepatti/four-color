# The n−4 fan is never D-reducible (Stromquist's 2-extension theorem)

Theorems (expected axioms `[propext, Classical.choice, Quot.sound]`; no generated files):

- `FourColor.Stromquist.stromquist_two_extension`: for any set `P` of ring traces,
  `(∀ α, AllTr (n + 2) α → KempeCoclosure P α) ↔ (∀ β, AllTr (n + 3) β → KempeCoclosure (ext2 P) β)`.
  Here `ext2 P` is the set of traces of a 2-extension B of a configuration A: the inner region v0 touches the four ring
  regions v1..v4 of B, and A is B with v2 and v3 removed. So B is D-reducible iff A is, in both directions.
- `FourColor.Stromquist.fan4_not_dred`: the trace set of the n−4 fan is not D-reducible, for every n ≥ 5.
- `FourColor.StromquistPort.port_two_extension`: the same theorem on the port's configuration maps.
  For a `ConfigProg cp` with ring ≥ 3, `PDRed cp ↔ PDRed (H :: R 1 :: Y :: cp)`, where
  `PDRed cp := DRed (cprsize cp) ((cpmap cp).map.RingTrace (cpmap cp).cpring.reverse)` reads the ring as `CReducible` does.
- `FourColor.StromquistPort.port_fan4_not_dred n`: `cpmap (fan4Prog n)` is not D-reducible, for every n.

Credit: the theorem is Walter Stromquist's (PhD thesis, 1975, Theorem 2). The n−4 fan result is a direct application of it.
Only the Lean formalization is new. These results are about D-reducibility only and say nothing about C-reducibility.

## What is proven and what is checked

- LEAN-PROVEN: all four theorems above, plus their tools:
  - `ringTrace_names`: the ring traces of any configuration program are the traces of proper colorings of its
    face-adjacency edge list `cpE`;
  - `pdred_R`: a rotation step never changes D-reducibility;
  - `cpE_ext`: the step `H :: R 1 :: Y` adds five edges and renames the old ones;
  - `pent_not_dred` and `P5_not_pdred`: the Pentagon is not D-reducible.
- CHECKED (not Lean): that `fan4Prog n` (the Pentagon followed by 2-extension steps with rotations 1, 0, 0, …) is the
  n−4 fan. Its `cpE` edge list was dumped from Lean and matched to an independently built n−4 fan graph by
  kernel-preserving graph isomorphism, for n = 5..14. A wrong head rotation (2 instead of 1) does not match.

## How the proof works

1. Traces (`Stromquist2Ext.lean`). Turning a trace of B into a trace of A changes only a fixed-length prefix. A chromogram's
   tail sees only the open chords crossing the cut, so the tail can be repaired by flipping chord bits and merging at
   most one pair of chords. Two finite tables (42 and 50 rows) give the repair for every prefix, and the kernel checks
   them with `decide`. No table is stored: `gen/GenTables.lean` (plain Lean, no Mathlib) finds them by search during
   the build. The proof also uses Stromquist's four-vertex lemma: every nonempty Kempe-closed set contains a
   trace in which v1..v4 are not all different colors.
2. Pentagon (`StromquistFan.lean`). The ring colorings that use all four colors form a Kempe-closed set (30-row table),
   and no coloring in it extends inward, so the Pentagon is not D-reducible. D-reducibility is invariant under ring
   rotation, so every chain of 2-extensions starting from the Pentagon is not D-reducible.
3. Port bridge (`StromquistPort.lean`). Ring traces of `cpmap cp` are traces of proper colorings of `cpE cp`. The program
   step `H :: R 1 :: Y` is exactly a 2-extension, and its rotated ring traces are `ext2` of the old ones.

## Build (Lean only)

`bash build.sh [WORKDIR]` (default `./_build`, not in git). It does four things:
1. Fetches the pinned Mathlib cache and uses the port in `../../../upstream/lean-port`.
2. Copies `src/` in, writes the witness tables with the `gentables` program, and builds `FourColorGeometry.StromquistPort`.
3. Checks that `#print axioms` gives exactly the standard three for all four theorems.
4. Compiles each `controls/*.lean`. Each must fail with `decide` proving its claim false; a failure for any other
   reason also fails the script.

Build of record (fresh copy, 4 cores, Mathlib cache present): table generator plus 53 modules compiled (19 here + 34
from the port), 3.3 minutes wall time, peak memory 3.3 GB for one Lean process (8.7 GB summed over parallel
processes), 115 MB of build output (37 MB here, including the generator, + 78 MB of port modules).

Negative controls:
- Ctl1SpliceTable: drop "v0 touches v3" from the 2-extension relation, and the splice table fails.
- Ctl2TableRow: corrupt one row of the Pentagon-splice table.
- Ctl3PentagonHub: drop one hub edge of the Pentagon program, and four-color ring colorings appear.
- Ctl4ExtEdge: without the v0–x edge, the new edges no longer force the 2-extension relation.
- Ctl5WrongRotation: `H :: R 2 :: Y` does not have the 2-extension edge shape.

Files: `src/FourColorGeometry/{Stromquist2Ext,StromquistFan,StromquistPort}.lean` are new. The rest of `src/` holds the
supporting files they import (ValencyLowering*, Fan/AdjEdges, Fan/FaceColor, Lean632/*).

# Thomassen: five colors from any lists

`FCT.Thom.five_choosable_map`: every plain, planar (Euler count), bridgeless map is 5-face-choosable. Give
every face a list of at least five colors; then each face can take a color from its list so that faces
across every edge differ. This is the map form of Thomassen's theorem (C. Thomassen, Every planar graph is
5-choosable, J. Combin. Theory Ser. B 62 (1994) 180-181). The cubic case `five_choosable_cubic` follows his
induction with four moves (chord, removal of an outer face, two-edge cut, and a degree-2 smoothing step);
every map then reduces to a cubic one by truncation (`Trunc.lean`). `Zoo/Thomassen.lean` proves his strong
form on inductively built near-triangulations.

Controls, generated in Lean from rotation systems (`FCT/Thom/CtlGen.lean`): the tetrahedron and the
octahedron satisfy the hypotheses (`tet_five`, `oc_five`); the seven-country map on the torus (Heawood) is
plain, bridgeless and cubic but not planar (`hw_not_planar`, Euler count 44 ≠ 42) and has no coloring from
five colors (`hw_not_five`), so the planarity hypothesis cannot be dropped. Each file in `controls/` must fail with its expected error.

`bash build.sh [WORKDIR]` builds everything and checks the axioms and controls (56 Lean files, 14.3k lines,
0.74 MB).

| | files | lines |
|---|---|---|
| `src/FCT/` base: our Lean model of maps and the tools these proofs use | 41 | 10.3k |
| `src/FCT/Thom/` and `src/Zoo/`: the proof and its controls | 15 | 4.1k |

The base is a subset of our own Lean model of maps; nothing here imports the Lean port or any generated
file. Standard axioms only (LEAN-PROVEN). The build takes about 2 minutes on 4 cores (plus the Mathlib cache),
peak 5.2 GB.

# Seven neighbors, Mayer's 7s, and Winn's lemma

Three classical results about a minimal counterexample to the four color theorem: it has a vertex of degree at
least 7 (Errera, Franklin, Winn); it has a vertex of degree at least 8 or two adjacent vertices of degree 7
(Mayer 1975); and every vertex of degree 5 or 6 has a neighbor of degree at least 7 (Winn 1937). Lean states everything in the dual map, where
"vertex of degree d" reads "face of arity d".

Theorems (expected axioms `[propext, Classical.choice, Quot.sound]`):

- `FourColor.WinnMayer.minimalCounterExample_has_arity_ge_seven`: seven neighbors.
  `G.MinimalCounterExample → ∃ x, 7 ≤ G.arity x`.
- `FourColor.WinnMayer.Mayer.minimalCounterExample_big_or_adjacent_sevens`: Mayer's 7s.
  `G.MinimalCounterExample → (∃ x, 8 ≤ G.arity x) ∨ (∃ y, G.arity y = 7 ∧ G.arity (G.edge y) = 7)`.
- `FourColor.WinnMayer.Winn.pentagon_touches_major`: Winn's lemma for degree 5. In a minimal counterexample, every
  vertex of degree 5 has a neighbor of degree at least 7.
- `FourColor.WinnMayer.Winn.minor_touches_major`: Winn's lemma for degree 6, with one exception. Every vertex of
  degree 6 has a neighbor of degree at least 7, unless all six of its neighbors have degree 6.

Credit: the seven-neighbor theorem is due to Errera, Franklin and Winn; the lemma is Winn's (1937, Theorem II); the
second theorem is Mayer's (1975, result (4)); the configuration W5 (a 5 surrounded by five 6s) is Chojnacki's. The Lean proofs, the
configuration lists and the two discharging rules used for Mayer's case are new.

## What is proven and what is not

- LEAN-PROVEN: the four theorems above.
- Not proven here: Winn's lemma for a 6 whose neighbors are all 6s. That case is proven in `../MixedWheels`
  (`FourColor.MW.minor_touches_major`, Winn's lemma without exception).

## How the proofs work

Each proof has the same three parts as the full theorem, on a much smaller scale.

1. Configurations (`Configs.lean`, `L2/Configs.lean`, `Mayer/Configs.lean`, `Lift/ConfigW5.lean`,
   `Winn/W6Vars.lean`). Each is given as a construction program, and a kernel-checked `*_shape` statement records
   the degrees it builds. The seven-neighbor theorem uses 5 configurations, Mayer's case 12, Winn's lemma 9 and one wheel.
2. Reducibility (`Red*.lean`, `L2/Red*.lean`, `Mayer/RedM*.lean`, `Winn/RedW6.lean`, `Lift/`). The certificates are
   computed while the files are built, and the kernel checks them. W5 has a four-edge contract without a triad, so
   it goes through the "no long lift" check of `Lift/`.
3. Unavoidability (`Present5.lean`, `Mayer/P*.lean` and `Mayer/Present*.lean`, `Winn/Present*.lean`, all written
   at build time). The seven-neighbor theorem and Winn's lemma need no discharging: Euler's formula gives a pentagon, and a case tree
   around it ends in a configuration or in a degree above the bound. Mayer's case uses two rules: a 5 sends 10 to an
   adjacent 7 whose two shared neighbors are 6s when the next two neighbors of the 5 are 5s or 6s, and 5 when they
   are a 6 and a 7. `Mayer/DisM.lean` and `Mayer/HubMaxM.lean` are the port's discharging core with this rule list.

Nothing in this folder is search output. Two generators in `gen/` write the large files during the build:

- `gen/GenTrees.lean` runs our own searches and writes every case tree (`Present5.lean`, `Winn/Present5.lean`,
  `Winn/Present6.lean`, and for Mayer's case `Mayer/P5_0.lean` to `Mayer/P5_11.lean`, `Mayer/P6_0.lean`,
  `Mayer/P7_0.lean`, `Mayer/Present5.lean` to `Mayer/Present7.lean`). The hub-5 tree of Mayer's case has 57,395
  leaves and about 10 MB of proof text; its search takes about 2.5 minutes on one core. Hubs 6 and 7 have 607 and
  145 leaves, the seven-neighbor theorem 195, Winn's lemma 43 and 65.
- `gen/GenW5.lean` (a compiled program built only from `../../Proofs/older/generators/leangen`) runs the certificate chain for
  W5 and writes `Lift/W5Mask.lean` and `Lift/W5Hyb.lean` in about a second.

The generators are not trusted: every step of the files they write is checked by the kernel when the file is
compiled, and a search that leaves an open case stops the build.

## Build (Lean only)

`bash build.sh [WORKDIR]` (default `./_build`, not in git). It does four things:
1. Fetches the pinned Mathlib cache and uses the port in `../../../upstream/lean-port` and the certificate
   generators in `../../Proofs/older/generators/leangen`.
2. Copies `src/` in, runs the two generators of `gen/` (their files exist only in the work directory), and
   builds the four root modules.
3. Checks that `#print axioms` gives exactly the standard three for all four theorems.
4. Compiles each `controls/*.lean`. Each must fail with `decide` proving its claim false; a failure for any other
   reason also fails the script.

Build of record (fresh work directory, 4 cores, Mathlib cache present, the port's modules already compiled):
73 modules of this folder plus the generators, 15.7 minutes wall time, 46 CPU-minutes. That includes the
2.5-minute hub-5 search, which runs while the seven-neighbor theorem and Winn's lemma compile. The generated files were checked
byte for byte against the files the original searches wrote.

Negative controls:
- Ctl1EulerRoot: the root case of the seven-neighbor theorem is not closed by reducibility alone.
- Ctl2MayerRoot: the same for the root of hub 7 in Mayer's case.
- Ctl3WinnAllSix: the all-6 exception cannot close the root of hub 6 in Winn's lemma.
- Ctl4W5WrongContract: a wrong contract for W5 fails the "no long lift" check.

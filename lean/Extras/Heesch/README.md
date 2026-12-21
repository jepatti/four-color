# Heesch 1972: a minimal counterexample is not made of degrees 5 and 7 alone

Heesch (J. Combin. Theory B 13 (1972) 46-55) proved that a minimal counterexample to the four color theorem cannot
have every vertex of degree 5 or 7. His proof combines nineteen reducible configurations R1-R19 (Table 2), each
with all vertices of degree 5 or 7, and a discharging argument in which clusters of 5s are the units. Lean states
everything in the dual map, where "vertex of degree d" reads "face of arity d".

Theorems (expected axioms `[propext, Classical.choice, Quot.sound]`):

- `FourColor.WinnMayer.Heesch.heesch_reducible`: all nineteen configurations are C-reducible.
- `FourColor.WinnMayer.Heesch.heesch_no_fit`: none of the nineteen occurs in a minimal counterexample.
- `FourColor.WinnMayer.Heesch.not_embed_hR18`: R18 does not occur (separately, since its kernel has no radius-two
  center, so it needs its own embedding argument).
- `FourColor.WinnMayer.Heesch.Dis.F.Cert.heesch_no6`: Heesch's theorem.
  `G.MinimalCounterExample → ¬ ∀ y, G.arity y = 5 ∨ G.arity y = 7`.

Credit: the theorem and the nineteen configurations are Heesch's (1972). The Lean proofs, the construction
programs and the case tree are new. The case tree uses 17 of the configurations: R11 and R15 are not needed.

## How the proofs work

1. Configurations (`Heesch/Configs.lean`): each is a construction program, and a kernel-checked `*_shape`
   statement records the degrees and ring size it builds.
2. Reducibility (`Heesch/RedR*.lean`). D-reducible: R1, R2, R4, R7, R11, R14-R18. One-edge contractions: R3, R5,
   R6, R9, R10, R12 and R19 (R19 is C-reducible by one 7-5 edge, not D-reducible as printed). R8 and R13 need four
   contracted edges with a triad. No certificate is stored: the compiled generator `Heesch/Gen/WriteBulk.lean`
   computes each one while the package is built and writes it as Lean files. Every intermediate result (each
   color permutation of the witness planes, each piece of the coloring fold, each relabelling swap, each pair
   check) is a literal stated and checked by `decide` in its own declaration, chained by the small lemmas of
   `Heesch/BulkSplit.lean`. Configurations with ring 13 and up are cut into eleven modules each, so no single
   check holds much in memory. `Heesch/Final.lean` collects them and shows that none occurs.
   R18 goes through `EmbedD.lean`, `PairRad.lean` and `R18.lean`: a copy of the port's embedding theorem
   in which "one kernel face at radius two of all others" becomes "any two kernel faces share one at radius two".
3. Discharging (`Heesch/Dis/`). Charge, at scale 210, is 42 on each corner of a 5 and -30 on each corner of a 7
   (total 2520 by Euler's formula, `Words.lean`). The rule (`RuleDef.lean`) has three steps: a triangle whose
   corners are all 7s pays, across each edge, to the triangle beyond it when that triangle belongs to a cluster
   of at least three 5s. Each 7 then hands its remaining charge to its 5-neighbors. Finally each cluster of 5s
   averages its charge. All moves are written as words in the hypermap's permutations, so the total is kept
   with no injectivity assumption. 7s end at or below zero. So some 5 ends positive, and `Canon.lean` lets this
   5 be rotated so that the pattern of its neighbors is the largest of its five rotations.
4. Case tree (`Heesch/Cert/`). A patch around that 5 is grown one vertex at a time (degree 5 or 7). Every leaf
   is closed in one of four ways: a configuration fits (`Fit.lean`, via the quizzes of step 2), the final charge
   is at most zero (`UB.lean`, `FUB.lean`), the patch contradicts itself (`FTab.lean`), or the root is not in
   its largest rotation. Nothing is stored here either: the compiled generator `HGen/` (searching with exact
   copies of the checker's own definitions; `Heesch/Gen/WriteCert.lean`) builds the tree, about 8,500 splits in
   about ten minutes, and writes it as about 800 modules (`FTree.lean`, `Refuted`). The kernel checks each one by
   `decide`. Patches are tables of the hypermap's permutations. The certificate lists each deduction, and Lean
   checks every one of them; the generator is not trusted.

## Controls (each must fail to compile)

Each must fail because `decide` evaluates its claim to false: an eleven-vertex strip against the pairwise radius
check; R2 with a program whose quiz is empty against the real-quiz guard; and four one-token corruptions of one
generated certificate module, written by the generator next to the real ones (a charge leaf made a rotation leaf,
a wrong configuration, a wrong external table, an emptied deduction list).

## Build

`bash build.sh` (needs ../WinnMayer, ../../Proofs/older/generators/leangen and ../../../upstream/lean-port). The WinnMayer
sources are copied unchanged from ../WinnMayer/src. The build generates the reducibility files and the case tree
first, then checks them one module at a time; the certificate modules run `JOBS` at a time (default 2).
Measured on a 4-core, 16 GB machine, starting from a fresh workspace, `JOBS=2`: about 2 h 17 min wall, 3.2 CPU-hours, at most 3.9 GB per process.
That covers the bulk writer (about 17 min), the tree search (about 10 min) and the 794 tree modules (about 70 min).
The reducibility modules stay at or under 3.4 GB. The package is 0.5 MB of
sources; the build writes about 600 MB of generated Lean files.

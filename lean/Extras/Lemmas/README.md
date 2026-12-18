# General lemmas from the literature

Lean proofs of classical lemmas about planar maps and D-reducibility, from Wernicke, Franklin and
Stromquist. Every theorem below is LEAN-PROVEN with only the standard axioms
`[propext, Classical.choice, Quot.sound]`. No table or certificate is stored: the two generated files
(the witness tables and the Theorem 4 certificate) are written during the build by Lean programs and
checked by the kernel.

The D-reducibility results are at the trace level. Here, a configuration is the set `P` of its ring
traces that extend, and `DRed m P` means every ring trace of length `m` lies in the Kempe co-closure of `P`.
Apart from Theorem 4 below, these results are about D-reducibility only.

## Discharging and light structures (`Hypermap`, any planar plain cubic connected map)

- `exists_pos_gcharge`: general discharging. If charge moves along edges by any edge-antisymmetric
  transfer, some face keeps positive charge (Euler's formula).
- `wernicke`: if every face has at least 5 sides, some pentagon touches a pentagon or a hexagon (Wernicke 1904).
- `franklin`: if every face has at least 5 sides, some pentagon touches two faces of at most 6 sides each (Franklin 1922).
- `light_triangle`: if every face has at least 5 sides, some node's three faces have at most 18 sides in total
  (light structures; the known sharp bound is 17).
- `Dodeca.light_triangle_instance`, `Dodeca.no_light14`: the dodecahedron meets every hypothesis above, so the
  theorems are not vacuous, and on it no node's faces have 14 or fewer sides in total.

## D- and C*-irreducibility (Stromquist 1975 PhD thesis, Ch. III)

- `stromquist_two_extension`: a 2-extension is D-reducible exactly when the original is (Stromquist Thm 2).
- `fan4_not_dred`: the n−4 fan is not D-reducible, for every n ≥ 5.
- `one_irred_ext2`: a 2-extension of a 1-irreducible configuration is 1-irreducible (Stromquist Thm 5).
- `fan4_oneIrred`: the n−4 fan is 1-irreducible for every n ≥ 5 (a weaker statement than C*-irreducibility; see `../FanCStar` for the full one).
- `interior_image`: if every extending trace of B compresses to an extending trace of A, and A is not
  D-reducible, then B is not D-reducible (Stromquist Thm 1).
- `five_legger`: a configuration with an interior vertex adjacent to five ring vertices is not D-reducible
  (Stromquist, corollary of Thm 1).
- `gradient`: merging two ring edges of B gives A's traces, and A is not D-reducible, so B is not D-reducible
  (Stromquist, corollary of Thm 1).
- `triad_not_dred`, `triad_oneIrred`: the Triad (three mutually adjacent fives) is neither D-reducible nor
  1-reducible (Stromquist).
- `interior_triad`: a configuration containing an interior copy of the Triad is not D-reducible (Stromquist).
- `chainT_not_dred`: every 2-extension chain grown from the Triad is not D-reducible.
- `constructible_not_dred`: every configuration built from the Pentagon and the Triad by rotations,
  2-extensions and interior images is not D-reducible (after Stromquist and Bernhart).
- `replacement`: replacing a boundary vertex of a configuration C by a copy of A keeps D-irreducibility
  when A and C are both not D-reducible (Stromquist Thm 3).
- `two_legger`, `hanging_pair`, `three_legger`: articulation points (Stromquist, corollaries of Thm 3).
  A configuration that an articulation vertex splits into D-irreducible wings is not D-reducible. For
  `two_legger`, one wing must stay D-irreducible after a 1-extension; a hanging pair of fives is such a wing.
- `stromquist_thm4_all`: a 3-extension of a C*-irreducible configuration is C*-irreducible, for every ring size
  (Stromquist Thm 4). C*-irreducible means some Kempe-closed set of non-extending ring traces meets every
  AB-diagram, so no reducer of that kind exists. The thesis proof missed a case, the fan from a far vertex;
  this proof repairs it with a two-sided game certificate. The certificate is not stored: `gen/GenThm4.lean`
  solves the game (3,056 positions, about 2 seconds) and writes a 75-position strategy, which the kernel checks.

Credit: the theorems are those of Wernicke (1904), Franklin (1922) and Stromquist (1975 thesis).
Only the Lean formalizations are new.

## Build (Lean only)

`bash build.sh [WORKDIR]` (default `./_build`, not in git). It does four things:
1. Fetches the pinned Mathlib cache and uses the port in `../../../upstream/lean-port`.
2. Copies `src/` in, runs `gen/GenThm4.lean` to write `StromquistGameCert2.lean`, and builds
   `FourColorGeometry.LightControls` and `FourColorGeometry.StromquistThm4`.
3. Checks that `#print axioms` gives exactly the standard three for every theorem above.
4. Compiles each `controls/*.lean`. Each must fail with `decide` proving its claim false; a failure for any
   other reason also fails the script.

Build of record (fresh copy, 4 cores, Mathlib cache present): two generators plus 40 modules compiled
(22 here + 18 from the port), 5.3 minutes wall time, peak memory 5.6 GB for one Lean process (7.9 GB summed
over parallel processes), 98 MB of build output (64 MB here, including the generators, + 34 MB of port modules).

Negative controls:
- Ctl1TriadTable: the Triad's open set with one row removed is not Kempe-closed.
- Ctl2TriadCount: a wrong count (83) of the Triad's extending ring traces (it has 84).
- Ctl3PentagonFourColors: a ring coloring of the Pentagon that uses all four colors does not extend.
- Ctl4SquareClass: the color-class test used for 1-irreducibility does find {v0, v2} in the coloring 0 1 0 1.
- Ctl5GreedyOddTrace: the greedy chromogram matches only traces that sum to zero.
- Ctl6DodecaHexagon: every face of the dodecahedron is a pentagon.
- Ctl7Thm4EmptyStart: the generated Theorem 4 certificate with its initial pattern set emptied is rejected.
- Ctl8Thm4OneSided: the generated certificate with every left-anchor, double-anchor and wrap edge removed
  (a one-sided strategy) is rejected.

Files: `src/FourColorGeometry/` holds the hand-written Lean; `gen/GenTables.lean` writes the
witness tables (the Kempe-closed trace sets W_P, W_T and the two C*-sets, each with a chromogram per trace,
and the three prefix-replacement tables) by search, and `gen/GenThm4.lean` writes the Theorem 4 certificate
(both plain Lean, no Mathlib). `Stromquist2Ext`, `StromquistFan` and
`ValencyLowering*` are also in the Fan4 package; they are copied here so this package builds on its own.

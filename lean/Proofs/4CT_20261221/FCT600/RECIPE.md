# FCT600: how the files are made

Theorem `FourColor.fourColorTheorem` (`FourColor/Complete.lean`) from 600 configurations: 581 of the original 633 and
19 smaller ones. Discharging uses RSST's 32 rules.

- 11 pieces reduced by contractions of up to eight edges (`Lean632/`).
- 4 pieces reduced by deleting two vertices and refilling the hole, G1 to G4 (`Genred/`).
- 4 pieces reduced by block counting (`Count/`): `Piece1014` (ring 10), `Piece553` (ring 11), `Piece465` (ring 12) and
  `Piece186` (ring 12). `Check.lean` and `Cert.lean` prove the method sound (`count_check_sound`).

`Kept.lean` holds the list and its quiz tree. `RedpartSound.lean` has one case for each new piece.

`generate.sh` writes the port certificates, the hub checks and the quiz tree, then regroups the hub step modules so they
build in parallel, and converts the tree to Lean's module system, which lowers memory. Every file it writes is listed in
`generated.md5`.

The block-counting weights solve a linear program and were computed with HiGHS. `gen_lp.sh W` recomputes them for
1014, 553 and 465. Another machine may find different weights that are equally valid. The kernel checks whichever are used.

Control (`Checks/Controls/Audit600.lean`): the size of the list and of the quiz tree, and block-counting checks on
damaged data, which must evaluate to `false`.

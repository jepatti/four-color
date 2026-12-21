# FCT542 (static share rule): how the files are made

Theorem `FourColor.fourColorTheorem` from 542 configurations: 523 of the original 633 and the same 19 smaller ones as
FCT600. Discharging uses RSST's 32 rules plus the share rule, written out as 12,588 static rule lines
(`src/FourColor/Discharge.lean`).

`generate.sh` documents each stage. The hub 6 to 11 presentations come from Gonthier and Werner's `present6.v` to
`present11.v`, adjusted by the records in `inputs/`. Heavy hub checks are split into groups of branches, and each group
is checked by the kernel. `inputs/Kept.lean` is this proof's list and replaces the one in `src/`.

Generating `Lean632/CertF17.lean` needs more than 13 GB. In our build it was generated separately and copied in. To do
the same, place it in the work folder and run `generate.sh` with `EFG_SKIP=F17`.

Controls: `Audit6_542`, `Ctl558`, `Audit542` and `SplitCtl542` in `Checks/Controls/`. `Ctl558` keeps its name from an
earlier list with the same share rule.

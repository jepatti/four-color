# Native542 (native share rule): how the files are made

Theorem `FourColor.Native558.fourColorTheorem` (`src/FourColorGeometry/Native558.lean`) from the same 542 configurations
as FCT542. Discharging uses RSST's 32 rules plus the share rule, stated once as a second phase, so it uses the port's
`Discharge.lean`. The names `Native558`, `WriteN558` and `S558` come from an earlier version with 558 configurations.

`generate.sh` documents each stage. It first writes a static tree for the same configurations (`static/`, which reads
`FCT542/inputs/`), then rewrites that tree's hub 7 to 11 checks into native ones from the records in `inputs/`:

- `class7.txt` to `class11.txt`: a split or a hubcap for each case; `override7.txt` and `override8.txt` replace 17 of them;
- `dfs9/10.txt` and `hc9/10.txt`: split trees of the heavy hub 9 and 10 checks;
- `slots7.txt` to `slots10.txt` and `lists.txt`: the order of the checks in the modules;
- `Em558.tpl`: a search, run during generation, that splits three hard cases (hub 7 case 3082, hub 8 cases 2606 and 2684).

These records are hints. A wrong one makes the build fail; it cannot make a false check pass.

Generating `Lean632/CertF17.lean` needs more than 13 GB. In our build it was generated separately and copied in. To do
the same, set `CERTF17=<path to the file>`. It must be the file as first generated: FCT542 later converts its own copy
to the module system, and that copy has a different md5.

How this was checked: all 3,689 files in `generated.md5` were generated from scratch and match the files of the proven
build. That build ran in several parts, not in one uninterrupted run, so we have no clean wall-clock time for it.

Controls: `Audit6_542`, `CtlNative558` and `Audit542` in `Checks/Controls/`.

# FCT616: how the generated files are made

> **Older proof, superseded.** This proof has been superseded by the 600 (reducibility) and 542 (share rule) proofs. It is kept in this repository for reference.

Theorem `FourColor.fourColorTheorem` (FourColor/Complete.lean): 616 configurations, RSST's 32 discharging rules,
G1-G4 delete-and-refill reducers. LEAN-PROVEN (std axioms).

`scripts/regenerate.sh FCT616` copies the port files and src/ into a work tree, then runs `generate.sh`: it compiles the
Lean generators in `generators/leangen` (Write616 and the Gen* libraries; they import only Lean core) and writes every
generated module (port certificates, new-configuration certificates, the kept tree, reduce lists, hub 5-11 presentation
checks, low-memory hybrids) from `inputs/` plus Gonthier–Werner's hub 7/8 presentations (`../../../../upstream/gonthier-coq/theories/proof`, converted by CoqToRsst).
Every generated file is then checked against `generated.md5` before the build. No Python or C in generation.

946 modules; builds with standard axioms only (LEAN-PROVEN).

# 600 and 542 configurations (version of 2026-12-21)

Three complete proofs of the four color theorem, built on the port and kept for history. The current proof is in [`../4CT_20261222/`](../4CT_20261222/README.md), which needs only Lean and Mathlib and builds much faster. All are LEAN-PROVEN: they build with the
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and their controls pass. This folder is
self-contained, except that it reads the port in `../../../upstream/`. The older proofs in `../older/` do not use it.

| Proof | What it proves | Modules | Build | Generation |
|---|---|---|---|---|
| FCT600 | The theorem from 600 configurations with RSST's 32 rules | 2,213 | 8.1 module-hours, largest module 4.8 GB | about 28 min, 10.6 GB |
| FCT542 | The theorem from 542 configurations with RSST's 32 rules and the share rule as static rule lines | 3,020 | 10.6 module-hours, largest module 4.8 GB | about 45 min, 11.7 GB, except one certificate that needs more than 13 GB |
| Native542 | The theorem from the same 542 configurations with the share rule stated once | 4,808 | 71.2 module-hours, largest module 17.4 GB | about 1 h 41 min, except the same certificate |

```sh
JOBS=4 MEM=12 bash scripts/regenerate.sh FCT600
JOBS=4 MEM=12 bash scripts/regenerate.sh FCT542
JOBS=4 MEM=18 bash scripts/regenerate.sh Native542
```

Native542 needs about 18 GB of free memory for one module (hub 11). A typical hub check needs about 3 GB.

FCT542 and Native542 have one certificate, `Lean632/CertF17.lean`, that needs more than 13 GB to generate. You can make that file on a
larger machine and copy it in; see each proof's `RECIPE.md`.

`JOBS` is the number of parallel Lean processes and `MEM` the memory budget in GB. Each run copies the port files and
`src/` into `_build/<proof>`, writes the generated files, checks them against `generated.md5`, builds, and then checks
the axioms and the controls. It needs `python3`, `patch` and Lean v4.34.0-rc2 (through elan).

| Folder | What |
|---|---|
| `src/` | Hand-written Lean and the stored block-counting data (`FourColor/Count/`) |
| `generators/leangen/` | Lean programs that write the certificates and hub checks |
| `generators/lpgen/` | Optional: the Python script that computes block-counting weights, `hs_weights.py` |
| `FCT600/`, `FCT542/`, `Native542/` | File lists, inputs, `generate.sh`, `generated.md5` and `RECIPE.md` |
| `Checks/` | Axiom checks and controls |
| `scripts/` | `regenerate.sh` and the build scheduler `bprn.py` |

The block-counting data is stored, not generated during the build: the weights (`PieceW*.lean`), the rank planes
(`Piece*B.lean`) and the small check modules (`Piece*O*`, `C*`, `V*`, `F*`, `K*`). None of it is trusted, because the
kernel checks all of it. The four pieces take about 1,000 files, 27,000 lines and 2.2 MB in total.

The weights come from a linear program. `generators/lpgen/hs_weights.py` is a Python script that solves it with HiGHS
(it needs numpy and scipy), and `FCT600/gen_lp.sh` runs it for three of the four pieces: 1014, 553 and 465. The weights of
`Piece186` are stored without a script that recomputes them. The build does not run any of this.

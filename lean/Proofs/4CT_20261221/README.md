# 600 and 542 configurations (version of 2026-12-21)

Two complete proofs of the four color theorem. Later versions will go in new dated folders next to this one. Both are LEAN-PROVEN: they build with the
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and their controls pass. This folder is
self-contained, except that it reads the port in `../../../upstream/`. The older proofs in `../older/` do not use it.

| Proof | What it proves | Modules | Build | Generation |
|---|---|---|---|---|
| FCT600 | The theorem from 600 configurations with RSST's 32 rules | 2,213 | 8.1 module-hours, largest module 4.8 GB | about 28 min, 10.6 GB |
| FCT542 | The theorem from 542 configurations with RSST's 32 rules and the share rule as static rule lines | 3,020 | 10.6 module-hours, largest module 4.8 GB | about 1 h 49 min, 11.3 GB, except one certificate that needs more than 13 GB |

```sh
JOBS=4 MEM=12 bash scripts/regenerate.sh FCT600
JOBS=4 MEM=12 bash scripts/regenerate.sh FCT542
```

FCT542 has one certificate, `Lean632/CertF17.lean`, that needs more than 13 GB to generate. You can make that file on a
larger machine and copy it in; see `FCT542/RECIPE.md`.

`JOBS` is the number of parallel Lean processes and `MEM` the memory budget in GB. Each run copies the port files and
`src/` into `_build/<proof>`, writes the generated files, checks them against `generated.md5`, builds, and then checks
the axioms and the controls. It needs `python3`, `patch` and Lean v4.34.0-rc2 (through elan).

| Folder | What |
|---|---|
| `src/` | Hand-written Lean and the stored block-counting data (`FourColor/Count/`) |
| `generators/leangen/` | Lean programs that write the certificates and hub checks |
| `generators/lpgen/` | Optional: how the block-counting weights were computed |
| `FCT600/`, `FCT542/` | File lists, inputs, `generate.sh`, `generated.md5` and `RECIPE.md` |
| `Checks/` | Axiom checks and controls |
| `scripts/` | `regenerate.sh` and the build scheduler `bprn.py` |

The block-counting data is stored, not generated during the build: the weights (`PieceW*.lean`), the rank planes
(`Piece*B.lean`) and the small check modules (`Piece*O*`, `C*`, `V*`, `F*`, `K*`). None of it is trusted, because the
kernel checks all of it. The four pieces take about 1,000 files, 27,000 lines and 2.2 MB in total.

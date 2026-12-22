# Older full proofs

Three earlier complete proofs of the four color theorem. Each is LEAN-PROVEN, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`). The newest proofs are in [`../4CT_20261221/`](../4CT_20261221/README.md).

| Proof | What it proves | Status |
|---|---|---|
| FCT616 | The theorem from 616 configurations with RSST's 32 rules | Superseded by FCT600; kept for reference |
| FCT558 | The theorem from 558 configurations with the share rule as static rule lines | Superseded by FCT542; kept for reference |
| Native558 | The theorem from 558 configurations with the share rule stated once | Superseded by Native542; kept for reference |

```sh
JOBS=2 bash scripts/regenerate.sh FCT616
```

The three proofs share the folders below. `FCT616/`, `FCT558/` and `Native558/` hold each proof's file lists, inputs,
`generate.sh`, `generated.md5` and `RECIPE.md`.

| Folder | What |
|---|---|
| `src/` | Hand-written Lean; `src/FILES.tsv` says which proof uses each file |
| `generators/leangen/` | Lean programs that write the certificates and hub checks (WinnMayer, MixedWheels and Heesch in `../../Extras/` use some of them too) |
| `Checks/` | Axiom checks and controls |
| `scripts/` | `regenerate.sh` and the build scheduler `bprn.py` |

Build costs are in [`../../README.md`](../../README.md).

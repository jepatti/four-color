# Older full proofs

Three earlier complete proofs of the four color theorem. Each is LEAN-PROVEN, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`). They are kept for history; the version after them is
[`../4CT_20261221/`](../4CT_20261221/README.md). The current proof is in [`../4CT_20261222/`](../4CT_20261222/README.md).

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
| `generators/leangen/` | Lean programs that write the certificates and hub checks |
| `Checks/` | Axiom checks and controls |
| `scripts/` | `regenerate.sh` and the build scheduler `bprn.py` |

Build costs: FCT616 946 modules, 5.8 module-hours, peak 6.0 GB; FCT558 4,326 modules, 16.1 module-hours, peak 13.1 GB;
Native558 3,761 modules, about 77 module-hours, peak 17.1 GB.

The work went through several intermediate lists before 616 and 558, and some file and folder names keep them: `Lean632/`
holds the new configurations and contraction lemmas, and `Conditional619.lean`, `Conditional625.lean` and
`Conditional616.lean` state earlier lists with the port's certificates as a hypothesis; no root theorem imports them. The
share rule's donor patterns are called `slackDrules` in `FourColor/Discharge.lean` and `slack558` in the native proof.

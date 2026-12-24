# upstream

Work this repository builds on.

| Folder | What | Source and version | License |
|---|---|---|---|
| `lean-port/` | Lean 4 port of the Gonthier–Werner proof, by Chris Emery. Copied here so the earlier full proofs build from this repository. | Snapshot (`git archive`, unchanged) of [corun1024/4ct](https://github.com/corun1024/4ct) at commit [`3db71e0`](https://github.com/corun1024/4ct/tree/3db71e0a786a1f19be04c5266fe3d06fed216885) (`3db71e0a786a1f19be04c5266fe3d06fed216885`, 16 Sep 2026) | MIT, Copyright (c) 2026 Chris Emery (`lean-port/LICENSE`) |
| `gonthier-coq/` (7 files) | G. Gonthier and B. Werner, formal proof of the four color theorem in Coq (now called Rocq). Only `theories/proof/present6.v`–`present11.v` (hub 6-11 presentations; hub 7-11 read by the 616 and 558 generators, hub 6 by the 558 generator) and the `LICENSE` are copied, unchanged. | [rocq-community/fourcolor](https://github.com/rocq-community/fourcolor) at commit `c1d6b1cd5288bea4b067aac13cdde3c18dffe018` (20 Aug 2026) | CeCILL-B, Copyright Microsoft Corporation and Inria (`gonthier-coq/LICENSE`) |

Nothing in `lean-port/` was changed. Port files we edited live in `lean/` and keep the port's MIT notice; each proof lists the port files it uses in its `port_files.txt`. The edited copies are, in the `src/` folders under `lean/Proofs/`, `FourColor/Complete.lean`, `Discharge.lean`, `Part.lean`, `RedpartSound.lean` and `Unavoidability.lean`; each starts with the port's copyright line.

`lean/Proofs/older/generators/leangen/CoqToRsst.lean` turns each `present<n>.v` into the line form our generators read; it gives the same case trees as Robertson, Sanders, Seymour and Thomas's `present7`–`present11`, so their files are not needed. `lean/Proofs/older/FCT616/inputs/present7.patch` and `present8.patch` (the same files are used for FCT558) are a small safety fix applied to that converted text before generation.

`lean/Proofs/older/FCT558/inputs/present6.fix` completes the hub-6 presentation for FCT558. The line form cannot cite a symmetric case whose conditions involve a fan position, so `CoqToRsst` writes the 9 such steps of `present6.v` as `R` lines; 2 further `Reducible` steps need a finer case split before the line-form check finds their configuration. `present6.fix` replaces those 11 lines with explicit case splits (`FixPresent.lean` applies it). The splits were found by a computer search, and Lean's kernel checks every hub-6 case in the FCT558 build, so they add nothing to trust. FCT616 and Native558 have no hub-6 input of their own: FCT616 uses the port's `Present6`, and Native558 reuses FCT558's hub-6 output.

The current proof, `lean/Proofs/4CT_20261222/`, the families and the Extras do not use the port. One file there, `RP/Statement.lean`, transcribes definitions from the same Coq development (`theories/proof/realplane.v` at the commit above, CeCILL-B); its license is next to it.

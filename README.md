# Towards a more understandable proof of the four color theorem

Jeff Patti and Claude (Anthropic)

Website: https://jepatti.github.io/four-color/

Stronger ways to prove configurations reducible, one discharging rule with a clear purpose (and a searched table of where
it applies), and whole families of configurations proven at once. Every result is labeled by how it
was checked:

- **LEAN-PROVEN**: checked by the Lean 4 kernel; `#print axioms` lists only `propext`,
  `Classical.choice`, `Quot.sound`.
- **CHECKED**: an independent exact program agrees.
- **SEARCH-ONLY**: found by our search and audited, not yet independently checked.

## Results

| Result | Status |
|---|---|
| Four color theorem from RSST's 633 configurations and 32 rules (`FCT.P633.fourColor`) | LEAN-PROVEN |
| Four color theorem from 600 configurations, RSST's 32 rules (`FCT.P600.fourColor`) | LEAN-PROVEN |
| Four color theorem from 542 configurations, share rule with its lines as rules (`FCT.P542.fourColor`) | LEAN-PROVEN |
| Four color theorem from 542 configurations, share rule as a second round (`FCT.P542.fourColor_native`) | LEAN-PROVEN |
| 17 of RSST's rules plus the share rule, with 600 configurations | CHECKED |
| n−2 fan, every hub degree n ≥ 6 (`Fan2.reducible`) | LEAN-PROVEN |
| n−3 fan, every n ≥ 6 (`Fan3.reducible`) | LEAN-PROVEN |
| Heptagon family, every hub ≥ 5 (`Heptagon.reducible`; includes RSST 24, 27, 113, 405) | LEAN-PROVEN |
| Hexagon-tail family, every hub ≥ 6 (`HexTail.reducible`) | LEAN-PROVEN |
| Hexagon fan, every hub ≥ 5 (`HexFan.reducible`; includes RSST 2, 5, 27, 329, 572) | LEAN-PROVEN |
| Twelve more families, each for every hub from its smallest member on (`F7.reducible`, `F12.reducible` and ten more; [list](lean/MoreFamilies/README.md)) | LEAN-PROVEN |

**Earlier proofs, kept for history.** `lean/Proofs/4CT_20261221/` and `lean/Proofs/older/` hold our earlier complete proofs (600 and 542 configurations, and before that 616 and 558). They start from Chris Emery's port and change it step by step, so they show the way from the port to the current proof. All are LEAN-PROVEN. The proof in `lean/Proofs/4CT_20261222/` replaces them.

The four full results are one proof in four variants, which differ in the configurations they use and in how charge moves.

Only the LEAN-PROVEN results can be rebuilt from this repository. CHECKED and SEARCH-ONLY results came from our Python and C search tools, which are not part of this release.

RSST estimated about 618 configurations with 8-edge contracts, and report finding sets of 609
(general reducibility) and 591 (with block-count reducibility as well); none of these lists was
published. Ours are machine-checked lists of those kinds, still a little above their numbers. Lists using the share rule have one extra rule,
so they are not directly comparable.

## How the Lean was written

Jeff Patti does not claim that the Lean is correct, and has only read parts of it. All of it was written by machine (Claude), and it is trusted only because the Lean kernel checks it. Every proof builds with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and the negative controls must fail. To trust a result, build it and run the axiom and control checks yourself.

## Check it yourself in five minutes

The quickest real check is the n−2 fan.
You need [elan](https://github.com/leanprover/elan) (the Lean installer), `git`, `curl`, a network
connection for the Mathlib cache, about 13 GB of disk and 5 GB of free memory.

```sh
git clone https://github.com/jepatti/four-color.git
cd four-color/lean/Families
ONLY="Fan2" bash build.sh
```

It downloads Lean 4.34.1 and the Mathlib cache, builds the part of our library about maps that the families use, then the
theorem, and prints its axioms. The last line should be:

```
OK: Fan2 LEAN-PROVEN, standard axioms (tests skipped)
```

Without `ONLY`, the script builds all four families and also runs the controls, which must fail.

The other proofs work the same way but cost more:

| Proof | Command (from `lean/`) | Build cost | Memory |
|---|---|---|---|
| The four families: n−2 fan, n−3 fan, hexagon tail, heptagon | `bash Families/build.sh` | about 20 minutes on 4 cores, 55 module-minutes | 7 GB |
| Thirteen more families: the hexagon fan and twelve others | `bash MoreFamilies/build.sh` | about 6 hours on a laptop with three jobs at a time, 16 module-hours; `ONLY="HexFan"` takes a few minutes | 6.5 GB |
| The lemmas: Wernicke, Franklin, Stromquist, Winn, Mayer, Heesch, wheels of pentagons and hexagons, the n−4 fan, Thomassen | `bash Extras/build.sh` | about 15 minutes on 4 cores, 35 module-minutes | 4.4 GB |
| Bernhart's wheels: hubs ringed by pentagons and hexagons | `bash Bernhart/build.sh` | about 16 minutes on 4 cores, 41 module-minutes | 5.7 GB |
| Ring equations and Riordan numbers | `bash Extras/Riordan/build.sh` | about 4 minutes on 4 cores | 9.2 GB |
| Fusion (sectors round an inner vertex) | `bash Extras/Fusion/build.sh` | about 3 minutes on 4 cores | 3.5 GB |
| Four color theorem, all four variants (633, 600, 542 static and native) | `bash Proofs/4CT_20261222/build.sh` | about 15 minutes on a laptop, 1.8 module-hours; the tests take about 22 minutes more | 4.4 GB per module, 9 GB with 8 threads |

The memory is that of the largest process; several run at once. A module-hour is one hour of one Lean process.
The earlier full proofs take 6 to 77 module-hours each; see their READMEs.
Details, and what each build checks, are in `lean/README.md` and each proof's own README.

## Layout

| Folder | What |
|---|---|
| `docs/` | GitHub Pages site: results, interactive figures, coloring playground |
| `lean/` | Lean 4 proofs, axiom checks and negative controls (see `lean/README.md`) |
| `upstream/` | Snapshot of Chris Emery's Lean 4 port ([corun1024/4ct](https://github.com/corun1024/4ct) at commit `3db71e0`, MIT), used by the earlier full proofs; and six Gonthier–Werner presentation files that the earlier proofs read (CeCILL-B; see `upstream/README.md`) |

## Credits

The full proof, the families, the lemmas and the wheels are new Lean code that needs only Lean and Mathlib. It is heavily inspired by G. Gonthier and
B. Werner's Coq proof (CeCILL-B) and Chris Emery's Lean 4 port of it (MIT). Our earlier full proofs build on that port
directly. The statement for the real plane transcribes Gonthier's definitions, and the proof uses the configurations and rules of N. Robertson,
D. P. Sanders, P. D. Seymour and R. Thomas, *The four-colour theorem*, J. Combin. Theory Ser. B 70
(1997). Harry Wang's Lean 4 proof inspired how it shows that nearby countries are different, and R. D. Barish's inspired
how some of the earlier proofs split their heaviest checks.
All sources are in `REFERENCES.md`.

License: MIT (see `LICENSE`). Upstream code keeps its own license, and so does one transcribed file, `RP/Statement.lean` in the current proof (CeCILL-B, license next to it).

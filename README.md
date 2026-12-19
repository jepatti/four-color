# Towards a more understandable proof of the four color theorem

Jeff Patti and Claude (Anthropic)

Website: https://jepatti.github.io/four-color/

Stronger reducibility, one discharging rule that says what it is for (with a searched table of where it applies), and families of
configurations proven for every hub degree at once. Every result is labeled by how it
was checked:

- **LEAN-PROVEN**: checked by the Lean 4 kernel; `#print axioms` lists only `propext`,
  `Classical.choice`, `Quot.sound`.
- **CHECKED**: an independent exact program agrees.
- **SEARCH-ONLY**: found by our search and audited, not yet independently checked.

## Results

| Result | Status |
|---|---|
| Four color theorem from 616 configurations, RSST's 32 rules | LEAN-PROVEN |
| Four color theorem from 558 configurations, with the share rule (static rule lines) | LEAN-PROVEN |
| Four color theorem from 558 configurations, share rule stated once (native, `FourColor.Native558.fourColorTheorem`) | LEAN-PROVEN |
| 17 RSST rules + share rule suffice, on a 619 list | CHECKED |
| n−2 fan, every hub degree n ≥ 6 (`not_embed_fan_n2`) | LEAN-PROVEN |
| n−3 fan, every n ≥ 6 (`not_embed_fan3_allN`) | LEAN-PROVEN |
| Heptagon family, every hub ≥ 5 (`heptagon_family_f7G`; includes RSST 24, 27, 113, 405) | LEAN-PROVEN |
| Hexagon-tail family, every hub ≥ 6 (`not_embed_h6_from6`) | LEAN-PROVEN |

Only the LEAN-PROVEN results can be rebuilt from this repository. CHECKED and SEARCH-ONLY results (such as the 619 list) came from our Python and C search tools, which are not part of this release.

RSST estimated about 618 configurations with 8-edge contracts, and report finding sets of 609
(general reducibility) and 591 (with block-count reducibility as well); none of these lists was
published. Ours are machine-checked lists of those kinds, still a little above their numbers. Lists using the share rule are a
different trade (one extra rule), not a like-for-like improvement.

## How the Lean was written

Jeff Patti does not claim that the Lean is correct, and has only read parts of it. All of it was written by machine (Claude), and it is trusted only because the Lean kernel checks it. Every proof builds with the standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and the negative controls must fail. To trust a result, build it and run the axiom and control checks yourself.

## Check it yourself in five minutes

The quickest real check is the n−2 fan, which builds on its own from the pinned Lean port.
You need [elan](https://github.com/leanprover/elan) (the Lean installer), `git`, `curl`, a network
connection for the Mathlib cache, about 11 GB of disk and 2 GB of free memory.

```sh
git clone https://github.com/jepatti/four-color.git
cd four-color/lean/Families/Fan2
bash build.sh
```

It downloads Lean v4.34.0-rc2 and the Mathlib cache, builds 55 modules, prints the axioms of
`FourColor.not_embed_fan_n2`, then compiles four negative controls, each of which must fail.
On a 4-core machine it took about 4 minutes after the downloads. The last line should be:

```
Fan2 OK: not_embed_fan_n2 LEAN-PROVEN, standard axioms, all controls fail.
```

The other proofs work the same way but cost more:

| Proof | Command (from `lean/`) | Build cost | Memory |
|---|---|---|---|
| n−2 fan | `bash Families/Fan2/build.sh` | about 10 CPU-minutes | 2 GB |
| n−3 fan | `bash Families/Fan3/build.sh` | about 1 module-hour | 7 GB per job |
| Hexagon tail | `bash Families/HexTail/build.sh` | about 3.1 module-hours | 11 GB |
| Heptagon | `bash Families/Heptagon/build.sh` | about 34 module-hours | 14 GB |
| n−4 fan (never D-reducible) | `bash Extras/Fan4/build.sh` | about 3 minutes on 4 cores | 3.3 GB |
| Seven neighbors, Mayer's 7s (WinnMayer) | `bash Extras/WinnMayer/build.sh` | about 16 minutes on 4 cores | 3.4 GB |
| General lemmas (Wernicke, Franklin, Stromquist) | `bash Extras/Lemmas/build.sh` | about 6 minutes on 4 cores | 5.6 GB |
| n−4 fan C*-irreducible | `bash Extras/FanCStar/build.sh` | about 6 minutes on 4 cores, including the lemmas it uses | 5.5 GB |
| Mixed wheels, the gap wheel, two-hexagon wheels, the remaining hub-7 wheels, the wheels 6 5 6 X, odd hubs with one odd run of pentagons, every remaining wheel up to ring 14 but one, and Winn's lemma in full | `bash Extras/MixedWheels/build.sh` | about 2¼ hours on 4 cores, plus the port | 5.5 GB |
| Heesch's no-6s theorem | `bash Extras/Heesch/build.sh` | about 2 h 20 min on 4 cores (3.2 CPU-hours) | 3.9 GB |
| 616 | `bash scripts/regenerate.sh FCT616` | about 25 min to generate, 5.8 module-hours | 6 GB |
| 558 static | `bash scripts/regenerate.sh FCT558` | about 16 module-hours | 13 GB |
| 558 native | `bash scripts/regenerate.sh Native558` | about 77 module-hours (measured on a busy laptop, so high) | 17.1 GB |

A module-hour is one hour of one Lean process; with several cores the wall time is shorter.
Details, and what each build checks, are in `lean/README.md` and each proof's own README.

## Layout

| Folder | What |
|---|---|
| `docs/` | GitHub Pages site: results, interactive figures, coloring playground |
| `lean/` | Lean 4 proofs, axiom checks and negative controls (see `lean/README.md`) |
| `upstream/` | Snapshot of Chris Emery's Lean 4 port ([corun1024/4ct](https://github.com/corun1024/4ct) at commit `3db71e0`, MIT), plus the six Gonthier–Werner presentation files the 616 and 558 generators read (CeCILL-B; see `upstream/README.md`) |

## Credits

Built on G. Gonthier and B. Werner's Coq proof (CeCILL-B), its Lean 4 port by Chris Emery
(MIT), and N. Robertson, D. P. Sanders, P. D. Seymour and R. Thomas, *The four-colour
theorem*, J. Combin. Theory Ser. B 70 (1997).

License: MIT (see `LICENSE`). Upstream code keeps its own license.

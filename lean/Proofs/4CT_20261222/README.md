# The four color theorem

One proof in four variants. It proves what Robertson, Sanders, Seymour and Thomas proved, in a new way that is heavily inspired by Gonthier and Werner's Coq proof and Chris Emery's Lean 4 port of it. A variant has two parts, both plain Lean lists: which configurations are used, and how charge moves. Each variant is a complete proof. They need only Lean 4.34.1 and Mathlib. All four are LEAN-PROVEN.

| Variant | Configurations | Charge moves by | Main theorem |
|---|---|---|---|
| `FCT/P633` | 633, the list of Robertson, Sanders, Seymour and Thomas | their 32 rules | `FCT.P633.fourColor` |
| `FCT/P600` | 600: 581 of those and 19 more | their 32 rules | `FCT.P600.fourColor` |
| `FCT/P542` | 542 | their 32 rules and the share rule, written out as rules | `FCT.P542.fourColor` |
| `FCT/P542` | the same 542 | their 32 rules, then a second round: only countries with too much charge share | `FCT.P542.fourColor_native` |

Every variant comes in three forms: `fourColor` is about planar maps given by their darts, `fourColor_graph` about planar graphs, and `fourColor_plane` about countries in the real plane.

Apart from the lists, everything is either a proof or is computed during the build. Compiled Lean programs (`Tool`, `Plan`) search for what is needed, and Lean's kernel checks the result. The theorems do not depend on what the programs say. Only the claim that the first 633 maps are the listed ones does: `FCT/Cfg/Make.lean` turns the lines of the table into maps with such a program. The proofs use only `propext`, `Classical.choice` and `Quot.sound`, and no `native_decide`.

## Building

```sh
bash build.sh
```

The script gets the Mathlib cache, builds all four variants, prints the axioms of the main theorems and runs the tests below. It needs [elan](https://github.com/leanprover/elan), `git`, `curl` and about 15 GB of disk (11 GB of it Lean and Mathlib). On a laptop the build took 15 minutes with 8 threads (1.8 module-hours, about 9 GB in all, 4.4 GB for the largest module). The tests add about 22 minutes; `SKIP_TESTS=1 bash build.sh` leaves them out.

## The lists

- `FCT/Cfg/Table.lean`: 652 configurations, one line each (the neighbors of every inner country). The first 633 are the list of Robertson, Sanders, Seymour and Thomas.
- `FCT/Cfg/Contractions.lean`: eight short lines, for four configurations that also need counting and four where an edge is exchanged.
- `FCT/RulesData.lean`: the discharging rules, one line each.
- `FCT/P542/Lines.lean`: the share rule, 2,730 lines of letters. `FCT/ShareLines.lean` explains how to read them; Lean adds the mirror images.
- `FCT/P*/Data.lean`: which configurations and rules one variant uses.

Two things are not stored but found during the build:

- **Contractions.** 395 configurations need some edges contracted. `Plan/Search.lean` tries sets of edges, small ones first, until one works.
- **Weights for counting.** `Plan/Weights.lean` finds them as approximate solutions of a linear program, rounds them and tests them exactly.

The kernel checks the reduction that comes out. If a search finds nothing, or something wrong, the build fails.

### How the share lines were found

The 2,730 lines came from search programs that are not in this repository. The method was:

1. Take the 32 rules and the 542 configurations, and list every neighborhood in which a country still has too much charge. All of these have a country with 7 or 8 neighbors in the middle.
2. In each of them, find the neighbors that must end with charge below 0, from what the neighborhood shows. One of them gets the extra unit. The first choice is the one with the most neighbors of its own.
3. Check every country again with the new lines. Where two senders give one receiver too much, move one of them to another neighbor that ends below 0, and repeat.
4. Merge neighborhoods that have the same receiver and together make one pattern. Each pattern is a line.

This was not a single run: the lines grew as configurations were dropped from the list one after another. The choice in step 3 is not unique either, so another search would give other lines that work as well. Nothing has to be believed about the search: `hub_bound` checks that with these lines no country keeps too much charge, and the build fails if a line that matters is missing or wrong (see `Tests/WrongShare.lean`).

## How a proof goes

1. **A smallest counterexample** (`FCT/Cubic`, `Faces`, `Birkhoff*`, `RingCut*`): it is cubic, every country has at least five neighbors, and short rings are trivial.
2. **Reducible configurations** (`FCT/Bulk`, `FCT/Red`): none of the 652 occurs in it. All variants share this part.
   - `ring_kit k` prepares one ring size: all color swaps on a ring of `k` countries.
   - `reduce_configs a to b` proves lines `a` to `b` of the table reducible, by swaps alone, by a contraction, by exchanging two edges, or by counting.
   - `join_configs` collects the ones that a variant uses.
3. **Discharging** (`FCT/Wheel`, `FCT/Near`, `FCT/P*/Hub`): every country ends with charge at most 0 unless a configuration is near it. That contradicts Euler's formula.
   - `hub_data n rules cfgs k m` prepares the countries with `n` neighbors, for `n` from 5 to 11. `hub_walk`, `hub_use` and `hub_bound` check them.
   - `big_data rules cfgs` does all countries with 12 or more.
4. **The share rule as a second round** (`FCT/Native`, `FCT/Wheel/Settled`, `FCT/P542/Native`): `native_bound` gets the bound for two rounds from the bound for the list with all lines written out. The one extra fact it needs is found by `share_data` and checked by `share_check`: a country that some line describes either gets nothing from the other lines, or has room for all they could bring.

## Making another variant

- **Another choice of configurations or rules:** edit `Data.lean`. The build fails with a message if a configuration is not reducible, or if some neighborhood keeps too much charge.
- **New configurations:** add lines to the table. A new variant needs a `Data.lean`, `Big.lean` and `Main.lean` like the others, and a line in `Layout.lean`.
- **A stronger way to remove colorings** (`FCT/Bulk/KitSound.lean`): anything that satisfies `Sound n f`, "`f` never removes a coloring that a closed set needs", can be a step. Counting is one example.
- **Another way to move charge** (`FCT/Assembly.lean`): a `Scheme` is any way of moving charge that keeps the total. A list of rules is one example, the second round another.
- **Splitting the work** into more or fewer files: change the numbers in `Layout.lean` and run `lake env lean --run Layout.lean`.

## Tests

- `Tests/WrongLists.lean` and `Tests/WrongShare.lean`: lists that Lean must refuse. A configuration, a rule or a twelfth of the share lines is left out, a rule is counted twice, the 600 list lacks its 19 new configurations, or a share line describes too many countries. `build.sh` checks that every command fails, and with the expected error.
- `Tests/Contraction.lean`: the side checks of one contraction, with a control that must be false.
- `FCT/Controls`: the kernel checks say no when something they need is missing, and the theorem fails without its hypotheses: a map with a bridge and the seven-country map on the torus are not four-colorable.
- `Tests/Axioms.lean` prints the axioms of all main theorems.

## Sources

- The 633 configurations and the 32 rules are those of N. Robertson, D. P. Sanders, P. Seymour and R. Thomas, *The four-colour theorem*, J. Combin. Theory Ser. B 70 (1997).
- Maps are given by darts and three permutations, the hypermaps of G. Gonthier and B. Werner's Coq proof. `RP/Statement.lean` transcribes the definitions of their `realplane.v`; it is under CeCILL-B, see `RP/LICENSE.CeCILL-B`. The rule that merged countries must not touch along a kept edge is inspired by their "no contract ring" condition. Our work started from Chris Emery's [Lean 4 port](https://github.com/corun1024/4ct) of that proof; no file here is taken from it.
- How `FCT/MultiFace.lean` shows that nearby countries are different is inspired by Harry Wang's [Lean 4 proof](https://github.com/Harry-Tech-Guide/Lean-4-Four-Color-Theorem-Formalization). No code was taken from it.
- Block counting goes back to F. Bernhart and D. Cohen and to M. Gismondi and E. R. Swart.

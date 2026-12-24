# More families

Thirteen more families of configurations, proved with the method of [`Families`](../Families/README.md): one theorem for each family, which holds for every size of the hub. The proofs need only Lean 4.34.1, Mathlib, the library about maps in [`Proofs/4CT_20261222`](../Proofs/4CT_20261222/README.md) and the theory in [`Families/Fam`](../Families/Fam). All are LEAN-PROVEN.

Each family is named by the numbers of its members in the list of Robertson, Sanders, Seymour and Thomas. The folder has the letter F and one of the numbers.

| Family | Round the hub with `N` sides | Behind them | Theorem | Holds for |
|---|---|---|---|---|
| Hexagon fan: 2, 5, 27, 329, 572 | three ring faces, a hexagon, `N − 4` pentagons | a pentagon | `HexFan.reducible` | `N ≥ 5` |
| 7, 13, 53, 361 | three ring faces, two hexagons, `N − 5` pentagons | a hexagon and a pentagon, the pentagon at the first hexagon | `F53.reducible` | `N ≥ 5` |
| 7, 14, 51, 360 | three ring faces, two hexagons, `N − 5` pentagons | a hexagon and a pentagon, the pentagon at the second hexagon | `F51.reducible` | `N ≥ 5` |
| 7, 37, 338 | three ring faces, a pentagon, two hexagons, `N − 6` pentagons | a pentagon | `F7.reducible` | `N ≥ 6` |
| 12, 48, 363 | three ring faces, a hexagon, a pentagon, a hexagon, `N − 6` pentagons | a hexagon and a pentagon | `F12.reducible` | `N ≥ 6` |
| 19, 82, 383 | three ring faces, two hexagons, `N − 5` pentagons | two hexagons and a pentagon | `F19.reducible` | `N ≥ 6` |
| 21, 98, 395 | three ring faces, a pentagon, two hexagons, `N − 6` pentagons | three hexagons | `F98.reducible` | `N ≥ 6` |
| 21, 99, 396 | three ring faces, two hexagons, `N − 5` pentagons | three hexagons | `F21.reducible` | `N ≥ 6` |
| 25, 31, 115 | three ring faces, a heptagon, `N − 4` pentagons | four pentagons | `F25.reducible` | `N ≥ 5` |
| 119, 421, 605 | three ring faces, a heptagon, a pentagon, a hexagon, `N − 6` pentagons | two pentagons | `F119.reducible` | `N ≥ 7` |
| 324, 329, 405 | three ring faces, an octagon, `N − 4` pentagons | three pentagons | `F324.reducible` | `N ≥ 5` |
| 326, 333, 409 | three ring faces, an octagon, `N − 4` pentagons | five pentagons | `F326.reducible` | `N ≥ 5` |
| 327, 340, 430 | three ring faces, an octagon, `N − 4` pentagons | two pentagons and a hexagon | `F327.reducible` | `N ≥ 5` |

- `reducible` says `FCT.Map.Reducible (member N)`: the member with a hub of `N` sides occurs in no minimal counterexample.
- `shape` says what `member N` is: how many ring faces and inner faces it has, and which faces lie round the hub and round every other inner face, in order.

The proofs use only `propext`, `Classical.choice` and `Quot.sound`, and no `native_decide`. Nothing is stored: every class and table is found by a search in compiled Lean while the proof builds, and Lean's kernel checks it.

## Building

```sh
bash build.sh                  # all families, then the tests
ONLY="HexFan" bash build.sh    # one family, or several separated by spaces
```

The script needs [elan](https://github.com/leanprover/elan), `git`, `curl` and the two folders named above.

The modules add up to 16 hours. With three jobs at a time, all families should take about six hours on a laptop. No process needs more than 6.5 GB of memory. The output is 7.2 GB, and Lean and Mathlib need another 11 GB. To check one family only, use `ONLY`: most take less than an hour.

| family | module minutes | largest process | output |
|---|---|---|---|
| `HexFan` | 4 | 2.6 GB | 62 MB |
| `F7` | 121 | 4.8 GB | 902 MB |
| `F12` | 40 | 4.7 GB | 349 MB |
| `F19` | 39 | 4.1 GB | 291 MB |
| `F21` | 16 | 3.6 GB | 124 MB |
| `F25` | 58 | 4.5 GB | 420 MB |
| `F51` | 68 | 3.2 GB | 545 MB |
| `F53` | 53 | 3.9 GB | 438 MB |
| `F98` | 112 | 6.5 GB | 864 MB |
| `F119` | 85 | 3.7 GB | 710 MB |
| `F324` | 18 | 3.1 GB | 179 MB |
| `F326` | 167 | 6.2 GB | 1,095 MB |
| `F327` | 180 | 5.0 GB | 1,201 MB |

## What is new here

[`Families/README.md`](../Families/README.md) explains how a proof goes: contract, read the ring as a word, repair the words with Kempe chains, one class of words at a time. These families need many more classes, so three parts were changed.

- **The search goes down from the goals** (`MoreSearch.lean`). It takes a guess for the order of the classes from one member of moderate size, looks only at the classes that a goal needs, and corrects the guess where it was wrong. It finds a proof with a few hundred classes where the plain search needs thousands. For most halves its guesses go wrong too often. There `RankSearch.lean` first ranks all classes exactly, at a member large enough to show every kind of class (`big_data ranked`). No theorem depends on what a search says.
- **Steps are smaller** (`More/Big.lean`). A step takes at most 100 classes, and its largest checks are cut into parts, each a theorem of its own. That keeps the memory low: most step files need about 3 GB, and the largest process, the search or the word check of a big family, stays below 7 GB.
- **Small members may use a contraction** (`More/Small.lean`), found by a search, where Kempe changes alone are not enough.

| Folder | What it holds |
|---|---|
| `More/` | the commands `big_data`, `big_words`, `big_cover`, `big_step`, `member_reduce` and `closed_reduce`, and the meaning of `shape` |
| `MoreSearch.lean`, `RankSearch.lean` | the searches, compiled |
| `HexFan/`, `F7/`, … | one folder for each family, laid out as in `Families` |
| `Layout.lean` | writes the step files, which hold only commands |
| `Tests/` | controls |

To add a family, follow the steps in `Families/README.md` with the commands above in place of the ones there.

## Tests

- `Tests/Right.lean`: the checks of the kernel that are new here, each on correct data.
- `Tests/Wrong.lean`: the same checks with one thing changed, and commands that must stop: an illegal contraction, a wrong reading of the hub's color, a configuration that is not reducible. `build.sh` tests that every one fails, and with the expected error.

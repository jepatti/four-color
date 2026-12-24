# Families

Four families of configurations, each reducible for every size of its hub: no smallest map that needs five colors contains a member. Each family is one theorem. The proofs need only Lean 4.34.1, Mathlib and the library about maps in [`Proofs/4CT_20261222`](../Proofs/4CT_20261222/README.md). All four are LEAN-PROVEN.

| Family | Round the hub with `N` sides | Theorem | Holds for |
|---|---|---|---|
| n−2 fan | two ring faces, `N − 2` pentagons | `Fan2.reducible` | `N ≥ 6` |
| n−3 fan | three ring faces, `N − 3` pentagons | `Fan3.reducible` | `N ≥ 6` |
| Hexagon tail | three ring faces, a hexagon, `N − 4` pentagons; behind the hexagon another hexagon, and a pentagon that touches it and the first two pentagons | `HexTail.reducible` | `N ≥ 6` |
| Heptagon | three ring faces, a heptagon, `N − 4` pentagons; two more pentagons behind the heptagon | `Heptagon.reducible` | `N ≥ 5` |

- `reducible` says `∀ N, FCT.Map.Reducible (member N)`: the member with a hub of `N` sides occurs in no minimal counterexample.
- `shape` says what `member N` is: how many ring faces and inner faces it has, and which faces lie round the hub, in order.

The proofs use only `propext`, `Classical.choice` and `Quot.sound`, and no `native_decide`. Nothing is stored: every class and table is found by a search in compiled Lean while the proof builds, and Lean's kernel checks it.

## Building

```sh
bash build.sh                    # all four, then the tests
ONLY="Heptagon" bash build.sh    # one family
```

The script needs [elan](https://github.com/leanprover/elan), `git`, `curl` and about 13 GB of disk (11 GB of it Lean and Mathlib). On a 4-core
cloud machine that runs three jobs at a time the build takes about 20 minutes. The largest process needs 7 GB of memory, and the output is 300 MB.

| family | module minutes | largest process | output |
| --- | ---: | ---: | ---: |
| `Fan2` | 1 | 2.4 GB | 14 MB |
| `Fan3` | 13 | 4.9 GB | 46 MB |
| `HexTail` | 8 | 5.0 GB | 34 MB |
| `Heptagon` | 31 | 7.0 GB | 114 MB |
| shared (`Fam`, `Search`) | 2 | 3 GB | 90 MB |

## How a proof goes

A family has a run of pentagons that can be as long as we like, next to a fixed **end piece**.

1. **Contract.** Some edges are contracted: every second pentagon of the run is merged with the hub, and a few pairs of faces in the end piece are merged. The smaller map has a four-coloring. `Fam/Contract` and `Fam/StripSparse` prove once, for every length, that such a contraction is legal, from a check of the end piece.
2. **Read the ring.** The colors of the ring faces, read in order, form a word. Two finite automata do the work of a table that would grow with the hub: `V` accepts every word that the contracted map can give, and every word of `V0` extends to a coloring of the inner faces.
3. **Repair.** Words of `V` that are not words of `V0` are repaired by swapping Kempe chains, in a few rounds. The words are grouped in classes, such as "this start, then any number of these letters, then this end", so one step treats infinitely many words at once. A step says: whatever way the Kempe chains run, some swap leads to a word that extends or to a class of an earlier step.
4. **Small members** are proved one by one by the same check that the four color proofs use for a single configuration.

The number of steps depends on whether the hub is even or odd, so each family has two halves with their own contraction.

| Folder | What it holds |
|---|---|
| `Fam/` | the theory: end pieces, contractions, automata, the certificate of a step and the proof that it is enough |
| `Fam/Gen/` | the commands `half_data`, `half_words`, `half_step`, `half_all`, `member_reducible` and `closed_reducible` |
| `Search/` | the searches, compiled. No theorem depends on what they say |
| `Fan2/`, `Fan3/`, `HexTail/`, `Heptagon/` | one folder for each family |
| `Tests/` | controls |

## Adding a family

1. **`Spec.lean`**: describe the end piece and the merged pairs, one `Spec` for even hubs and one for odd ones. `Fam/Make.lean` explains the numbers. The end piece is written as a short list of moves that add its triangles.
2. **`Member.lean`**: define `member N` and state `shape`. Read the shape off the map with `Piece.hub_of`, so that it is certain which family was proved.
3. **`Small.lean`**: list the members that are too small for the general argument.
4. Add a line for each half to `Layout.lean` (how many steps, and how many of them in one file) and run `lake env lean --run Layout.lean`. The files `Data`, `Words`, `S0`, `S1`, … and `All` that it writes hold only commands.
5. **`<Family>.lean`**: join the two halves and the small members in the theorem `reducible`. Then add the family to `lakefile.toml`, `build.sh` and `Tests/Axioms.lean`.

`half_data` stops with a message if the contraction is not legal or not enough. `Search.explore` lists the sets of merged pairs that work for one small member; try two sizes of the same parity and keep a set whose number of rounds does not grow. More pentagons of the run in the end piece (`e`, or a longer list of moves) give more room for a contraction.

If one file needs too much time or memory, put fewer steps in it.

## Tests

- `Tests/Right.lean`: the checks of the kernel, each on correct data.
- `Tests/Wrong.lean`: the same checks with one thing changed, and searches that must stop: an illegal contraction, a contraction that is not enough, two families joined, a class left out. `build.sh` tests that every one fails, and with the expected error.
- `Tests/Axioms.lean` prints the axioms of all theorems.

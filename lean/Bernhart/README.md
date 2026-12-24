# Bernhart's wheels

Frank Bernhart conjectured in 1974 (Conjecture 7.8(a)) that a country is reducible if all its neighbors are pentagons and hexagons: no smallest map that needs five colors contains such a country. This folder proves the conjecture for several classes of these countries. The country is called the **hub**, and its neighbors are listed in order round it. All theorems are LEAN-PROVEN. The proofs need only Lean 4.34.1, Mathlib and the libraries in [`Extras`](../Extras/README.md), [`Families`](../Families/README.md) and [`Proofs/4CT_20261222`](../Proofs/4CT_20261222/README.md).

A **run** is a row of pentagons between two hexagons. What matters is how many runs have an odd number of pentagons. The hubs with at most one odd run are in [`Extras`](../Extras/README.md) (`Wheels`), except for an odd number of hexagons with no pentagon.

| Hub | Theorem | Holds for |
|---|---|---|
| even, exactly two odd runs, both of three pentagons or more | `long_runs` | any number of hexagons and any runs |
| even, exactly two odd runs, a single pentagon and three pentagons or more | `one_pentagon` | any number of hexagons and any runs |
| even, exactly two odd runs, with a single hexagon between them on one side | `one_hexagon` | any number of hexagons and any runs |
| `6 5 6 5 6 5 … 5`, the last run odd | `long_one_one` | every length of the last run |
| `6 5 5 5 6 5 6 5 … 5`, the last run odd | `long_three_one` | every length of the last run |
| seven hexagons | `seven_hexagons` | this size only |
| nine hexagons | `nine_hexagons` | this size only |

The names are in the namespace `Bernhart`, and `Bernhart.lean` imports them all. Each says `FCT.Map.Reducible (ofSizes w).conf`, where `w` lists the sizes of the neighbors: the configuration occurs in no minimal counterexample. The proofs use only `propext`, `Classical.choice` and `Quot.sound`, and no `native_decide`. Nothing is stored: every class and table is found by a search in compiled Lean while the proof builds, and Lean's kernel checks it.

## Building

```sh
bash build.sh
```

The script needs [elan](https://github.com/leanprover/elan), `git`, `curl` and about 12 GB of disk, nearly all of it Lean and Mathlib. A clean build takes about 16 minutes on 4 cores with up to 9 GB of memory. `JOBS=2` needs less memory and more time. At the end the script prints the axioms of the seven theorems and runs the controls.

## How the proofs go

**Two odd runs.** The hub is contracted with every second place of the ring. The contracted map has a four-coloring, and it gives the ring a coloring in which these places have the color of the hub. The colorings that occur this way fall into a few classes, each described by a finite automaton that works for every number of neighbors. A Kempe exchange leads from each class to earlier ones or to colorings that extend to the hub and its neighbors.

**One long run.** The contraction is the same. If the hub keeps the color of one place of the ring, two pentagons can be taken out of the long run without harm (`Fold.lean`). So one finite table for the shortest run is enough for every length.

**Hexagons only.** The hub has an odd number `n` of hexagons round it. Here the hub is contracted with every place of the ring that lies between two hexagons. This needs one step more than a contraction of edges: a further edge is pulled apart, so that the two countries at its ends become one (`Join.lean`). That is proved for every odd `n ≥ 5`, and so is the fact that only one coloring of the ring is then left to deal with (`HexWords.lean`). For that one coloring there is a finite table for `n = 7` and `n = 9`.

| Folder or file | What it holds |
|---|---|
| `Bernhart/Bits` to `Bernhart/Class` | the certificate of a step between classes, and the proof that it is enough |
| `Bernhart/Feet` | the contraction, for any list of pentagons and hexagons |
| `Bernhart/Finite`, `Bernhart/TableCmd` | the check of a finite Kempe table |
| `Bernhart/OneHex`, `LongRuns`, `OnePent`, `TwoRuns` | two odd runs |
| `Bernhart/OneRun` | one long run |
| `Bernhart/Join`, `HexJoin`, `HexCol`, `HexWords`, `Hex/`, `HexWheels` | hexagons only |
| `KempeSearch/` | the searches, compiled. No theorem depends on what they say |
| `Tests/` | controls: `Wrong.lean` repeats checks with one thing changed, and `build.sh` tests that every one fails with the expected error |

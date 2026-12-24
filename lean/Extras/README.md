# Extras

Theorems about minimal counterexamples and reducible configurations, most of them from the older literature, and Thomassen's theorem on lists of five colors. The proofs need only Lean 4.34.1, Mathlib, the library about maps in [`Proofs/4CT_20261222`](../Proofs/4CT_20261222/README.md) and the folders `Fam` and `Search` of the [families](../Families/README.md). All of them are LEAN-PROVEN and use only `propext`, `Classical.choice` and `Quot.sound`, with no `native_decide`. No table or certificate is stored: compiled Lean finds them while the proof builds, and Lean's kernel checks them.

`FCT.Map.Good G` says that the map `G` is a minimal counterexample to the four color theorem, and `FCT.Map.Reducible C` says that the configuration `C` occurs in none. Everything is stated for maps, where a face with `d` sides stands for a vertex of degree `d`.

## Winn, Mayer and Heesch

| Theorem | What it says about a minimal counterexample |
|---|---|
| `WinnMayer.minor_touches_major` | every face with 5 or 6 sides has a neighbor with at least 7 (Winn 1937) |
| `WinnMayer.has_seven` | some face has at least 7 sides (Errera, Franklin, Winn) |
| `WinnMayer.hexagon_not_all_six` | no hexagon has six hexagons around it |
| `WinnMayer.Mayer.big_or_adjacent_sevens` | some face has at least 8 sides, or two faces with 7 sides touch (Mayer 1975) |
| `Heesch.not_only_five_seven` | some face has neither 5 nor 7 sides (Heesch 1972) |
| `Heesch.nineteen_reducible` | Heesch's nineteen configurations are reducible |

Every proof is a search round one face. Suppose the theorem is false. Then no face near the hub has the sizes that it promises, and the search goes through all the ways to surround the hub that are left. Each of them contains a reducible configuration. Winn's lemma needs nothing else, since Euler's formula gives a face with 5 sides. For Mayer and Heesch charge moves between the faces first, and only hubs that end with a positive charge matter: Mayer's theorem has two rules of our own, and Heesch's uses the 32 rules of Robertson, Sanders, Seymour and Thomas. Heesch's own proof moves charge in another way.

The configurations are 18 for Winn and Mayer (`WinnMayer/Table.lean`), and Heesch's nineteen and six more (`Heesch/Table.lean`), one line for each.

## Wheels of pentagons and hexagons

`Wheels.ofSizes w` is a hub whose neighbors have the sizes `w`, in order round the hub.

| Theorem | Neighbors of the hub | Known from |
|---|---|---|
| `Wheels.reducible_pair` | hexagons and pairs of pentagons in any order, with at least one pair | Franklin 1922 |
| `Wheels.reducible_one` | the same and one more pentagon, so that just one run of pentagons is odd | Winn 1938 |
| `Wheels.reducible_six` | an even number of hexagons | Birkhoff 1913 |
| `Wheels.reducible_twoSix` | two hexagons between two odd runs of pentagons | Winn 1938 |
| `Wheels.Single.reducible` | three or more hexagons and two or more odd runs, with at most 14 ring faces: 54 wheels | |

The first four hold for every size of the hub. Together the five cover every wheel of pentagons and hexagons with at most 14 ring faces, except those with an odd number of hexagons and no pentagon. A hub with `N ≥ 6` sides and `N − 1` pentagons round it, with a last neighbor of any size, contains the n−2 fan of the [families](../Families/README.md), so it is reducible too.

The first three have one proof. The hub and every second neighbor are contracted with the ring faces that they touch. A finite automaton reads the colors of the ring faces and accepts those that extend. Two pentagons can be replaced by two hexagons (`spider_flat`), which leaves four kinds of wheel, and a search finds the exchanges of Kempe chains for each (`Wheels/Kinds.lean`). Two hexagons between odd runs need no exchange.

### Franklin's wheel

`FCT.Map.no_franklin_wheel`: no minimal counterexample has a face with `n ≥ 5` sides surrounded by `n − 2` hexagons and two neighboring pentagons. Franklin proved it for even `n` in 1922. `Wheels.reducible_pair` contains this case. `FranklinWheel` proves it by a hand argument, with no search and no automaton:

1. Merge the hub with every second hexagon and with the ring faces between them (`Merge`). The merged map has fewer faces (`MergeMin`), so it can be colored.
2. Undo the merge. Each neighbor of the hub has two colors left, and they can be colored (`Cycle`) unless `n` is odd and all the other ring faces have one color.
3. In that case one exchange of a Kempe chain is enough (`Main`, cases A and B).

`Clean` shows that in a minimal counterexample the faces round the wheel are distinct and touch only where they should.

## D-reducibility and C-reducibility

`Lemmas` has classical results about which configurations can be reducible at all. They are stated for the set of ring colorings that extend, written as color sums along the ring.

- `exists_pos_charge`, `wernicke`, `franklin`, `light_triangle`: moving charge in general; some pentagon touches a pentagon or a hexagon (Wernicke 1904); some pentagon touches two faces with at most 6 sides (Franklin 1922); three faces that meet have at most 18 sides in all. They hold for every map whose faces have at least 5 sides, and `Dodeca` shows on the dodecahedron that such maps exist.
- `stromquist_two_extension`: a 2-extension is D-reducible exactly when the original is (Stromquist 1975, Theorem 2). `two_extension` is the same for graphs.
- `fan4_not_dred`, `fan4_not_dred_graph`: the n−4 fan is not D-reducible, for every `n ≥ 5`.
- `one_irred_ext2`, `fan4_oneIrred`: a 2-extension keeps 1-irreducibility (Stromquist's Theorem 5), so the n−4 fan is 1-irreducible.
- `interior_image`, `five_legger`, `gradient`, `triad_not_dred`, `triad_oneIrred`, `interior_triad`, `chainT_not_dred`, `constructible_not_dred`, `replacement`, `two_legger`, `hanging_pair`, `three_legger`: Stromquist's Theorems 1 and 3 and what follows from them.
- `stromquist_thm4_all`: a 3-extension keeps C*-irreducibility, for every ring (Stromquist's Theorem 4). The proof in the thesis misses a case, the fan from a far vertex; this one covers it.

`FanCStar.fan4_cstar_irred` proves more about the n−4 fan with `n ≥ 6`: it has no reducer without interior vertices at all. For this fan a 2-extension does not keep the property, so the proof goes another way: a finite automaton with 57 states describes the open set of ring colorings for every `n` at once, reducers are trees, and a closed list of relations between the states, found by a compiled search, covers all of them. We are not aware of an earlier proof. The size `n = 5` is not covered.

## Thomassen

`FCT.Thom.five_choosable_map`: give every face of a plane map without bridges a list of five colors or more; then every face can take a color from its list so that neighbors differ (Thomassen 1994). `five_choosable_cubic` is the case of cubic maps, proved by his induction, and `Trunc.lean` reduces every map to it. The tetrahedron and the octahedron show that the hypotheses can be met. The map of seven countries on the torus has no coloring with five colors (`hw_not_five`), so the hypothesis that the map is plane is needed.

## Building

```sh
bash build.sh                       # everything, then the tests
ONLY="Wheels Heesch" bash build.sh  # some parts
```

The script needs [elan](https://github.com/leanprover/elan), `git`, `curl` and about 13 GB of disk (11 GB of it Lean and Mathlib).

On a 4-core cloud machine that runs three jobs at a time everything takes about 15 minutes, with the part of the base that it needs. The largest process needs 4.4 GB of memory, and the output is 610 MB.

| part | module minutes | largest process | output |
| --- | ---: | ---: | ---: |
| `Lemmas` | 5 | 2.8 GB | 44 MB |
| `FanCStar` | 11 | 3.9 GB | 14 MB |
| `Wheels` | 10 | 3.2 GB | 295 MB |
| `WinnMayer` | 1 | 3.4 GB | 14 MB |
| `Heesch` | 6 | 4.4 GB | 232 MB |
| `Thomassen` | 1 | 2.3 GB | 19 MB |
| shared (`Traces`, `Gen`, `Around`) | 1 | 1.1 GB | 17 MB |

| Folder | What it holds |
|---|---|
| `Lemmas/`, `FanCStar/`, `Wheels/`, `WinnMayer/`, `Heesch/`, `Thomassen/` | the theorems |
| `Around/` | the search round a face of a minimal counterexample, and the commands `reduce_table`, `join_table` and `around_data` |
| `Traces/` | color sums along the ring, and bracket words that match them |
| `Gen/` | the other searches, compiled. No theorem depends on what they say |
| `Tests/` | controls |

`Riordan/` and `Fusion/` need only Mathlib. Each has its own `build.sh` and README.

A theorem of the kind "every minimal counterexample has a face like this near that one" needs only a table of configurations and a list of what the faces near the hub cannot be: `WinnMayer/Winn.lean` is the shortest example.

## Tests

`Tests/Wrong.lean` has checks with one thing changed: a configuration left out, a hypothesis dropped, a wrong list of names, a map on the torus. `build.sh` tests that every one fails, and with the expected error. `Tests/Axioms.lean` prints the axioms of all theorems.

Credit: the theorems are those of the authors named above, unless it says otherwise. The Lean proofs, the automata and the searches are ours.

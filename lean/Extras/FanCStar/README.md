# The n−4 fan is C*-irreducible for every n ≥ 6

The n−4 fan is a hub of degree n joined to n−4 consecutive vertices of degree 5. It is not D-reducible
for any n ≥ 5 (`fan4_not_dred`, in `../Fan4` and `../Lemmas`). This package proves more: it has no
C-reducer without interior vertices either, for every n ≥ 6.

```
theorem FourColor.FanCStar.fan4_cstar_irred (n : ℕ) (hn : 6 ≤ n) : CStarIrred (fan4 n) (n + 1)
```

LEAN-PROVEN with only the standard axioms `[propext, Classical.choice, Quot.sound]`. No table or
certificate is stored: the closed list of values is computed by a Lean program while the build runs and
is then checked by the kernel.

## What the statement says

The definitions are Stromquist's (1975 PhD thesis, Ch. III), as formalized in `../Lemmas`
(`StromquistC.lean`). An AB-diagram is a reducer with no interior vertices: the ring closed up by chords
and by merging ring vertices. `CStarIrred P m` says that some Kempe-closed set of ring colorings, none of
which extends into the configuration, contains a coloring of every AB-diagram on the ring of `m` vertices.
So no such diagram can serve as a reducer. `fan4 n` is the set of ring colorings that extend into the
n−4 fan; its ring has n + 1 vertices.

Scope:
- Only reducers without interior vertices are excluded. Reducers that keep interior vertices are not covered.
- n = 5 (ring of 6) is not part of the Lean statement. We checked it by exhaustive search only.
- The weaker `fan4_oneIrred` in `../Lemmas` covers every n ≥ 5 for Stromquist's 1-irreducibility.

We believe the result is new. Stromquist proved that a 3-extension keeps C*-irreducibility (his Theorem 4);
the n−4 fan is built by 2-extensions, where the corresponding statement is false for sets in general, so
this proof goes a different way.

## How the proof works

1. The open set. `Wc (fan4Seq n)` is Stromquist's splice of the Pentagon's four-color set along the chain
   of 2-extensions that builds the fan. `Wc_open`: it is Kempe-closed and none of its colorings extends.
2. A finite automaton. Reading the ring's vertex colors once around, 57 states decide membership in this
   set for every n at once (`FanCStarAuto.lean`). One marked transition, the seam, is where the word closes.
3. Diagrams are trees. Undoing a diagram's chords and merges one at a time gives a tree. The value of a
   tree is the set of state pairs the automaton can connect across it, one relation per edge color. Chords
   and merges act on values by relation products.
4. A closed list. Starting from the single-edge values, a Lean program (`genItems`) forms all products,
   keeps only minimal values, and stops when nothing new appears: 273 values, 44,971 combinations. The
   kernel checks that every combination contains a value of the list and that every complete value has a
   fixed point (`certS_closed`, `certS_roots`).
5. `core`: by induction on the diagram's steps, every diagram that can be colored at all has a coloring
   that the automaton accepts.
6. `link`: an accepted word, rotated so the seam sits at the third edge, is a coloring in the open set.

Relations are packed into one natural number (64 bits per row), so a product is a few big-number
operations and the kernel does about a thousand per second.

## Files

`src/FourColorGeometry/`:
- `FanCStarAuto.lean`: the automaton.
- `FanCStarPack.lean`: packed relations, values, the closure check.
- `FanCStarGen.lean`: the generator and the command that turns its output into a definition.
- `FanCStarCert.lean`, `FanCStarCkA.lean`, `FanCStarCkB.lean`, `FanCStarClosed.lean`: the generated list and its kernel check.
- `FanCStarBits.lean`: soundness of the packed product.
- `FanCStarCore.lean`: the induction on diagrams.
- `FanCStarOpen.lean`: the open set.
- `FanCStarLink.lean`: accepted words are in the open set.
- `FanCStarMain.lean`: the theorem.
- `FanCStarControl.lean`, `FanCStarControlDef.lean`: the generator run on a smaller set, for the control.

The Stromquist layer (`StromquistC`, `StromquistFan`, `StromquistOneFan`, `StromquistThm4` and what they
import) is not copied here: `build.sh` takes it, and its two generators, from `../Lemmas`.

## Build

```
bash build.sh
```

Needs elan (Lean v4.34.0-rc2), network for the pinned Mathlib cache, and the `../Lemmas` package beside
this one. A fresh build on 4 cores took 5.7 minutes, including the Stromquist layer from `../Lemmas`
and its generators. The largest single process used 5.5 GB; the two kernel-check modules can run at the
same time, so allow about 8 GB. The source is 14 files, about 1,600 lines, 120 KB. The script prints the
axioms of the main theorems and runs the controls.

## Negative controls

Each file in `controls/` must fail to compile because `decide` evaluates its claim to false.
- `Ctl1SmallerLanguage.lean`: the same generator on a strictly smaller set (each absorbed vertex of
  degree 5 must take a color not among its four neighbors). The check finds a complete value with no
  fixed point, that is, a diagram this set misses.
- `Ctl2ShiftedList.lean`: the list without its first value is not certified closed.

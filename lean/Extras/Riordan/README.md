# Riordan: the ring equations at every ring size

Take a connected plane graph with an outer walk of n edges. For every way to color the walk with four colors,
count the ways to color the whole graph. These counts satisfy a family of linear equations (after Birkhoff and
Lewis, 1946). This package proves how many values the equations leave free, for every n.

| Theorem (`FCT.Riordan`) | Statement |
|---|---|
| `Pl.eqs` | the counts of every plane graph satisfy the ring equations |
| `finrank_sol` | the space of solutions `Sol n` has dimension `riordan n`, for every n |
| `span_pl` | the counts of plane graphs span `Sol n`, so they satisfy no other linear equation |
| `riordan_values` | the numbers: 1, 0, 1, 1, 3, 6, 15, 36, 91, 232, 603, 1585, 4213, 11298 for n = 0 to 13 |
| `kempe_sol`, `class_sol` | the equations also hold for the colorings of a single Kempe class, and for any set of colorings closed under Kempe swaps |
| `four_not_enough` | at n = 12, equations that each look at four ring vertices are not enough: an explicit function satisfies all of them and breaks a ring equation |

LEAN-PROVEN with only the standard axioms `[propext, Classical.choice, Quot.sound]`.

## What the statements say

A coloring of the walk is written as the word of color differences along its edges; the colors are the elements
of (ℤ/2)². `Pl n f` says that `f` counts the colorings of a connected plane graph with outer walk of length n.
These graphs are built from one vertex by gluing an edge or a cycle to a corner and by drawing edges outside.
`rot c f` is the ring equation for one of the three pairings of the colors, and `Sol n` is the space of functions
on words of length n that satisfy all three. For `kempe_sol` the graph is any finite graph with a closed walk
that behaves like an outer walk: two paths between alternating places of the walk always meet (`Outer`).

## How the proof goes

With the colors as 1, a, b, c in 2 × 2 matrices, the equations say that a function does not change under the
rotations of space. Read in the basis E, H, F, such a function is known from its values on Riordan paths (`Mat.lean`).
In the other direction, every such path gives a cactus graph, with one cycle for each block of a non-crossing
partition, and the counts of these graphs are independent (`Count.lean`). For a Kempe class, a term of the equation
is a coloring that is off at one edge; swapping one chain pairs these terms with opposite signs (`Class.lean`).

The sizes 3, 6 and 15 for n = 4, 5, 6 are in D. Marcotte, *On the Birkhoff–Lewis equations*. The general count may follow from
known results on chromatic joins (Tutte 1993; Cautis and Jackson 2003). We have not made a full literature search
and do not claim it is new.

## Build

`bash build.sh [WORKDIR]` builds everything and checks the axioms and controls (8 Lean files, 2.4k lines). It needs only
Mathlib and stores no generated file or input. The build takes about 4 minutes on 4
cores (plus the Mathlib cache), peak 9.2 GB for the check at n = 12 and 3.6 GB for the rest.

`src/FCT/Riordan/Controls.lean` has the controls that must pass: two crossing pairs of equal edges, and four mutually adjacent vertices in
crossing order, break the equations. Each file in `controls/` must fail with its expected error.

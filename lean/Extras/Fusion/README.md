# Fusion: sectors round an inner vertex

Let v be an inner vertex of a configuration that touches the ring. Its ring neighbors form t runs with W vertices
in total. Between two runs lies a sector: a smaller configuration whose ring is v, the last vertex before the gap, the
stretch of ring in the gap, and the first vertex after it.

`FCT.Fusion.fused`: if W ≥ 3, t + W ≥ 5 and no sector is D-reducible, then the whole configuration is not D-reducible.
`FCT.Fusion.fusion` is the same with any predicate for "this ring coloring extends".

LEAN-PROVEN with only the standard axioms `[propext, Classical.choice, Quot.sound]`.

## Scope

- Kempe chains only. Configurations that are reducible after a contraction (C-reducible) are not covered.
- This is a version of Allaire and Swart's Conjecture A (*J. Combin. Theory Ser. B* 25 (1978), 339–362) for Kempe chains alone.
  We have not found it proved elsewhere, but have not made a full literature search.
- A configuration enters only through the set of ring colorings that extend into it (`Fused` puts them together from the sectors).

## How the proof goes

`DRed n Ext` says that every nonempty consistent set of colorings of an n-ring holds one that extends. `Cons D` says that
Kempe swaps, along some non-crossing pattern of chains, never lead out of D. A sector that is not D-reducible has a consistent
set that never extends. These sets are glued one after another round a central ring made of the runs of v with one extra vertex
per sector (`Glue.lean`, `Assemble.lean`). On the central ring we use the colorings with all four colors, which are consistent
from ring size 5 on (`cons_four`), so every color for v is blocked. If one sector alone blocks every color, all colorings
of the central ring are used instead (`cons_full`, `free`).

## Build

`bash build.sh [WORKDIR]` builds everything and checks the axioms and controls (7 Lean files, 1.6k lines). It needs only Mathlib
and stores no generated file or input. The build takes about 3 minutes on 4 cores
(plus the Mathlib cache), peak 3.5 GB.

`src/FCT/Fusion/Controls.lean` has the controls that must pass: the 5-wheel is not D-reducible (`wheel5`), the 4-wheel is (`wheel4`),
and three 5-wheels round a vertex of degree 6 are not. Each file in `controls/` must fail with its expected error: the proof
for the 5-wheel does not go through for the 4-wheel, and three ring neighbors in a row are not enough for the theorem.

# n-2 fan: reducible for every hub degree n >= 6 (LEAN-PROVEN)

**Root theorems:** `FourColor.not_embed_fan_n2 {n} (hn : 6 ≤ n) {cf} (hp : cf.prog = fanProg n)` (src/FourColorGeometry/Flip/FanEvenAllN.lean,
even n via the flip route; odd n via `FourColorGeometry/Fan/FanOddReducible.lean`).
**Expected `#print axioms`:** `[propext, Classical.choice, Quot.sound]`.
**Count:** hand-written 55 files, 13,418 lines, 0.68 MB (src/); generated: none (generated.md5 empty).
**Build:** 55 modules, about 2 minutes wall on a 14-core laptop, build output 118 MB.
No generators: every file is hand-written; kernel checks run by `decide` inside the modules.

## Build (Lean only)
`bash build.sh [JOBS] [WORKDIR]` (JOBS is accepted and ignored; default `./_build`, not in git). Fetches pinned Mathlib (cache), uses the port snapshot in `upstream/lean-port` (corun1024/4ct @ 3db71e0),
copies `src/` in, builds `FourColorGeometry.Flip.FanEvenAllN`, checks `#print axioms` is exactly the standard three, then compiles
each `controls/*.lean`, which must fail with `decide` proving its claim false (a failure for any other reason also fails the script).
**Negative controls:** Ctl1RingAr (ring-arity tracker on `[Y]`), Ctl2Radius2 (radius-2 check on the hub-12 fan + 2 Y steps),
Ctl3Contract (n = 7 contract cc* with edge 3 added does not compile; the real cc* does).

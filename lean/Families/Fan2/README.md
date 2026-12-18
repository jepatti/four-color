# n−2 fan, every hub degree n ≥ 6

Theorem: `FourColor.not_embed_fan_n2`. Expected axioms: `[propext, Classical.choice, Quot.sound]`. No generated files.

## Build (Lean only)
`bash build.sh [JOBS] [WORKDIR]` (JOBS is accepted and ignored; default `./_build`, not in git). Fetches pinned Mathlib (cache), uses the port snapshot in `upstream/lean-port` (corun1024/4ct @ 3db71e0),
copies `src/` in, builds `FourColorGeometry.Flip.FanEvenAllN`, checks `#print axioms` is exactly the standard three, then compiles
each `controls/*.lean`, which must fail with `decide` proving its claim false (a failure for any other reason also fails the script).
**Negative controls:** Ctl1RingAr (ring-arity tracker on `[Y]`), Ctl2Radius2 (radius-2 check on the hub-12 fan + 2 Y steps),
Ctl3Contract (n = 7 contract cc* with edge 3 added does not compile; the real cc* does), Ctl4Shape (one pentagon too many
in the hub's run of `fanProg 8`).
**Measured** (clean build on a 14-core laptop): 55 modules, about 2 minutes wall, build output 118 MB.

**Shape:** `Fan/FanShape.lean` reads off each member's map (not its program) the ring size `n + 1`, `n − 1` kernel faces
and a hub with `n` sides whose neighbours going round are 2 ring vertices then `n − 2` pentagons; `FanShape.shape` proves it
for `fanProg n`, hubs 6 to 20 (`decide`). **Every hub size:** `Fan/FanShapeN.lean` proves the same shape for every
`n ≥ 6` (`FanShapeN.fan_shape_allN`, in closed form in `m = n − 6`): ring size `n + 1`, `n − 1` kernel faces, and
`Shape.HubLink` for the hub: it has `n` sides, its neighbours are exactly ring `m + 6`, ring `0`, then the pentagons
`kf 0, kf 3, …, kf (m + 4), kf 2` in that order round it, two of them are adjacent exactly when they are next to each
other (no chord), and the labels read round are `0, 0, 5, …, 5`. Controls `ctl_run`, `ctl_deg`, `ctl_chord` refute a
wrong run, a wrong degree and a chord at every size.
**RSST:** only the hub-5 member is in the 633 list (configuration 1), and the theorem starts at n = 6. The optional
cross-reference `Fan/RSST.lean` (last step of `build.sh`, not imported by the proof) scans all 633 configurations for the
n − 2 fan shape and finds it only at configuration 1, hub 5 (`rsst_scan`).

# Native558 (native share rule): how the generated files are made

Theorem `FourColor.Native558.fourColorTheorem` (FourColorGeometry/Native558.lean): 558 configurations, RSST's 32 rules plus
ONE native share rule, G1-G4. LEAN-PROVEN, std axioms. Uses the port's Discharge.lean, not the static one.

`scripts/regenerate.sh Native558` runs `generate.sh`: a static FCT558 generation in a side tree (its rule tables and
pre-hoist hub checks are the starting point), then `generators/leangen/WriteN558.lean` writes the hub 7-11 native checks
from the records in `inputs/` (class7-11: split or hubcap per class; override7/8; dfs9/10 and hc9/10: split trees of the
heavy hub 9/10 checks; slots7-10: module slot order; lists.txt). The three hand-split cases (hub 7 class 3082, hub 8
classes 2606 and 2684) are found by a search run inside the tree (`inputs/Em558.tpl`) after the N7/N8 definitions build.

All 3,652 generated files have the md5s in `generated.md5`. The regenerated tree builds end to end:
3,761 modules, 17.1 GB peak for the largest one.

# FCT558 (static share rule): how the generated files are made

> **Older proof, superseded.** This proof has been superseded by the 600 (reducibility) and 542 (share rule) proofs. It is kept in this repository for reference.

Theorem `FourColor.fourColorTheorem`: 558 configurations, RSST's 32 rules plus the share rule as static rule lines
(12,588 lines), G1-G4. LEAN-PROVEN (std axioms).

`scripts/regenerate.sh FCT558` runs `generate.sh`, all in Lean (`generators/leangen`: Write558, Gen558 and the shared Gen*
libraries). Hub 6-11 presentations come from Gonthier–Werner's `present6-11.v` (`../../../../upstream/gonthier-coq/theories/proof`,
converted by CoqToRsst); hub 6 then gets the explicit case splits of `inputs/present6.fix` (FixPresent; see
`upstream/README.md`), hubs 7 and 8 the safety patch `inputs/present7/8.patch`. Stages: emit (hub 6-11 presentation checks
with the presentation fixes `inputs/fix*.txt`), defs (share-rule
tables; the rule lists are read by evaluating FourColor.Discharge inside the tree), hoisting of the hub 7/8 spoke bounds
(`inputs/hoist7/8.txt`), E/F/G certificates, rule modules (bodies evaluated from FourColor.FastHub inside the tree).

The 4,120 generated files have the md5s in `generated.md5`.

Built end to end: regenerate, md5 check, then 4,326 modules (16.1 module-hours, largest module 13.1 GB):
LEAN-PROVEN, standard axioms only.

# Wheels of pentagons and hexagons, the gap wheel, and Winn's lemma without exception

Theorems (expected axioms `[propext, Classical.choice, Quot.sound]`). In each, "does not embed" means the
configuration cannot appear in a minimal counterexample to the four color theorem.

- `FourColor.not_embed_fr m`: Franklin's wheel, a hub of degree m + 5 whose neighbors are m + 3 hexagons and two
  adjacent pentagons, does not embed, for every m. Credit: Franklin 1922.
- `FourColor.MW.not_embed_mixed bs`: a hub whose neighbors read, around the hub, as any word in the blocks `6` (one
  hexagon) and `55` (two adjacent pentagons), with at least one block of each kind, does not embed. The hub may have
  any degree, odd or even. Credit: Franklin 1922, p. 231, states the odd case as a remark without proof; later lists
  (Bernhart 1974, Mayer 1975) quote it as known. We are not aware of an earlier written proof.
- `FourColor.MW.not_embed_six m`: a hub of even degree 2m + 4 whose neighbors are all hexagons does not embed.
  Credit: Birkhoff 1913.
- `FourColor.MW.hexagon_not_all_six`: in a minimal counterexample no hexagon has six hexagon neighbors.
  This is `not_embed_six 1` restated on face sizes.
- `FourColor.MW.minor_touches_major`: in a minimal counterexample every face with 5 or 6 sides has a neighbor with
  at least 7 sides. Credit: Winn 1937, Theorem II.
- `FourColor.PG.not_embed_pg j` (j odd) and `FourColor.PG.not_embed_pg_odd_all j` (j even, j ≥ 2): the gap wheel,
  a hub of degree j + 3 whose neighbors are j + 2 consecutive pentagons and one more face of any size, does not
  embed. Together they cover every hub degree from 4 up, so in particular a hub surrounded only by pentagons
  (including the words `55 55 … 55`) does not embed. No Kempe change is needed for either parity.
  Credit: Franklin (1922), for an n-gon with n − 1 pentagon neighbors; only the Lean formalization is ours.

- `FourColor.TH.not_embed_two_six α β`: a hub whose neighbors are two hexagons separated by two runs of
  pentagons of odd lengths 2α + 1 and 2β + 1 (hub degree 2α + 2β + 4, every even degree from 4 up) does not embed.
  Contract: the spider of the mixed wheels plus a separate "satellite" (the second hexagon merged with its two
  corner ring faces); no Kempe change. Credit: Winn 1938 (a hub whose neighbors are pentagons and hexagons with
  fewer than three hexagons is reducible); only the Lean formalization is ours.

- `FourColor.TH2.not_embed_two_six_odd α β`: a hub of odd degree 2α + 2β + 5 (every odd degree from 5 up) whose
  neighbors are two hexagons separated by an even run of 2α pentagons and an odd run of 2β + 3 pentagons does not
  embed. Contract: a spider with chosen legs and one foot each, plus a separate four-edge chain from a ring face
  through the second hexagon and the next two pentagons back to the ring; no Kempe change. Credit: Winn 1938, as
  above; only the Lean formalization is ours. With the two theorems above and `MW.not_embed_mixed`, every wheel of
  pentagons and exactly two hexagons is covered except 6 5 6 5^(2k) (a single pentagon between the hexagons on one
  side and an even run on the other), which the next theorem covers for k >= 2.

- `FourColor.TH3.not_embed_656 k (hk : 2 ≤ k)`: a hub of odd degree 2k + 3 (every odd degree from 7 up) whose
  neighbors are, in cyclic order, a hexagon, a pentagon, a hexagon and 2k pentagons does not embed. Contract: a
  pure spider (legs: the first hexagon, every second pentagon of the long run, the second hexagon). Unlike the
  wheels above this one needs Kempe changes: some colorings of the contracted map do not extend (control
  `Ctl8SixFiveSixNeedsKempe`). Credit: Winn 1938, as above; only the Lean formalization is ours. With it, every
  wheel of pentagons and exactly two hexagons is covered except the hub of degree 5, 6 5 6 5 5.

- `FourColor.TH3.not_embed_656_hub5`: that last wheel, 6 5 6 5 5 (hub degree 5), does not embed. The port's own
  reducibility check (`checkReducible`, with a one-edge contract) accepts it and the kernel evaluates the check
  (`TH3/W3Hub5.lean`). With it, every wheel of pentagons and exactly two hexagons is covered (Winn 1938).

- `FourColor.SymT.not_embed_a9 xb (hodd : xb.count true % 2 = 1)`: a hub whose neighbors are, in cyclic order, a
  hexagon, a pentagon, a hexagon and then any sequence X of blocks `6` (`true`) and `55` (`false`) with an odd
  number of hexagons (so the hub degree is even) does not embed, for every such X at once. Contract: a pure
  spider (legs: the even wheel faces; feet: every even ring position except the corner beside the lone pentagon).
  Some colorings of the contracted map need one Kempe change. A single tagged Kempe certificate covers every hub:
  ring letters carry a passive tag (hexagon private vertex or corner), so one universal 5/6 wheel automaton
  (`SymT/WheelExt.lean`) serves every word. `generators/GenA9.lean` builds both automata, runs the tagged solver
  (`generators/GenKempeT.lean`) and emits the certificate and the automaton labels at build time; the kernel checks
  the certificate (`SymT/A9C`) and the labels (`SymT/A9Lab.lean`). Control `Ctl9A9WrongAutomata`. Credit: Winn
  1938 (Mayer's A9); only the Lean formalization is ours.

- `FourColor.SymT.not_embed_a9g xb b (hpar : (xb ++ [b]).count true % 2 = 0)`: the whole of Winn's A9 at even hubs.
  The hub's neighbors read a hexagon, a pentagon, the blocks X, a last block (`b = true`: a hexagon, which is
  `not_embed_a9`; `b = false`: a pentagon pair), with an even number of hexagons among X and the last block. With
  `b = false` the hub sees one odd run of at least three pentagons with a hexagon on one side, and blocks `6` / `55`
  elsewhere, i.e. a pairs-and-hexagons wheel in which one hexagon beside a pair became a pentagon. Same spider,
  same single certificate: the contract automaton lets its last private letter be a pair corner. Credit: Winn 1938
  (Mayer's A9); only the Lean formalization is ours.

- `FourColor.SymT.not_embed_odd xb b (hodd : (xb ++ [b]).count true % 2 = 1) (h5 : 3 ≤ (a9Mid xb b).length)`: a hub
  of odd degree `≥ 5` whose neighbors are pentagons and hexagons with exactly one run of consecutive pentagons of
  odd length and at least one hexagon. Around the hub: a hexagon, the blocks `xb` and `b` (`true` = a hexagon,
  `false` = two adjacent pentagons), then the pentagon `L` (an end of the odd run). Spider contract: legs = the
  even faces other than `L`, feet = every block corner except the corner `a` of `L` (`SymT/OddGood.lean`). A
  contract coloring of the ring is, after a color permutation, a word of one of four contract classes
  (`SymT/OddWord.lean`); a four-round Kempe game over eleven regular classes (`SymT/OddStep.lean`, `game`) puts
  every one of them in the Kempe co-closure of the colorings that extend to the wheel. The classes read a pentagon
  pair as two hexagon syllables whose shared middle corner may take any color, so one set of classes serves every
  block word. `generators/OddCls.lean` defines the class automata, `generators/GenOdd.lean` runs the tagged
  solver per class and emits the certificates and labels at build time; the kernel checks them in the stub
  modules `SymT/OddC` (no stored data). Control `Ctl10OddHubWrongClass`. We are not aware of an earlier proof of
  the statement for every odd hub.
- `FourColor.SymT.not_embed_odd1 k (hk : k % 2 = 0) (hk2 : 2 ≤ k)`: the case of one pentagon and `k + 2` hexagons
  (hub degree `k + 3`), as a corollary. Hub 7 is the case Mayer's A10 leaves out.

Only the Lean formalization is new, apart from the proof of the mixed-wheel statement as noted above.

- `FourColor.TH4.not_embed_hub7 (hcf : cf ∈ hub7Wheels)`: the eight hub-7 wheels 6555656, 6555665, 6555666,
  6556565, 6556566, 6556665, 6556656, 6565656 (neighbors in cyclic order; rings 10 and 11) do not embed. Each is
  reducible by a bulk certificate that `Hub7/Gen/WriteBulkW.lean` (the Heesch package's low-memory writer, here
  for these eight) writes at build time and the kernel checks, about 2.5 GB per module. With the theorems above,
  this covers every vertex of degree 7 whose neighbors have degrees 5 and 6, except those with at most one
  pentagon neighbor or exactly two non-adjacent ones: Mayer's A10 (Winn, Heesch). Only the Lean formalization is
  ours.
- `FourColor.Ring14.not_embed_ring14 (hcf : cf ∈ ring14Wheels)`: the fifty-one wheels with ring size at most 14
  that none of the theorems above covers, apart from the hub-7 all-hexagon wheel (two or more odd runs of
  pentagons, hubs 5 to 11; listed in `Ring14/Configs.lean`, each written starting with a hexagon), do not embed. Each is D-reducible; the same writer
  (`Ring14/Gen/WriteBulkR.lean`) writes its bulk certificate at build time and the kernel checks it, about 10-70 s
  and 2.5-2.7 GB per wheel. With the theorems above and the hub-5 all-hexagon wheel W5 (`Extras/WinnMayer`,
  `not_embed_cfW5`), every wheel of pentagons and hexagons with ring size at most 14 is covered except the hub-7
  wheel ringed by seven hexagons, which is not D-reducible. This is a check of each wheel, not a proof for a
  family: nothing is claimed for larger rings.

## What is not covered

- A hub with an odd number of hexagon neighbors and no pentagons. The method cannot reach it: the control
  `Ctl2OddHexagonWheel` shows where it stops.
- Wheels with a single pentagon between two hexagons, or three or more pentagons in a row, except the cases above
  (gap wheel, two-hexagon wheels). All two-hexagon wheels are covered.

## How the proof works

1. Contract (`MW/MWSpider.lean`, `MW/MWLegal.lean`). Number the ring so that the corners between consecutive wheel
   faces sit at even positions. A "spider" of contract edges joins the hub to every second wheel face (a leg) and each
   leg to its corners. In a coloring of the contracted map all even ring positions get the hub's color B, and odd
   positions get other colors. The contract is legal because every hexagon on the wheel is exempt from the
   triad condition; the port's lift lemma is used in a form with such exemptions (`Lean632/LemmaB5X.lean`).
2. Two-list cycle (`MW/MWExt.lean`, `MW/MWGood.lean`). With the ring colored that way, the hub must take B and each
   wheel face has at most two colors left. A cycle with two-color lists can be colored unless it is odd and all
   lists agree. So for an even hub the coloring always extends, with no Kempe change.
3. One Kempe change (`MW/MWDyck.lean`, `MW/MWGood.lean`). For an odd hub the only bad ring coloring has all odd
   positions equal. One Kempe interchange repairs it, whatever the chain structure outside, provided the last wheel
   face is a pentagon. This is proven for every chain structure at once, on ring traces.
4. Port side (`MW/MWName.lean`, `MW/MWCompat.lean`, `MW/MWReducer.lean`). The wheel is a configuration program built
   by recursion on the word; its adjacency, face sizes and contract compatibility are proven for every word.
5. Winn's lemma (`MW/MWWinn.lean`, `MW/MWWinnFull.lean`). The WinnMayer package proves the lemma with one exception,
   a hexagon with six hexagon neighbors. `hexagon_not_all_six` removes it.
6. Gap wheel (`PG/`). The configuration is a hub, j + 2 consecutive pentagons w_0 … w_{j+1} and one ring face z in
   the remaining slot (a hub surrounded only by pentagons is not a configuration program, but it contains this one).
   The contract is the spider through the even pentagons; for odd hub degree it gets a second part, the path
   z – w_{j+1} – r_{j+1} (`PG/PGOddA.lean`), which shares no face with the spider. Then the hub takes B and the
   pentagons are colored in pairs from two-color lists, left to right. Lemma behind it: a chain of pairs with shared
   two-color lists and end conditions a, b can be colored unless a = b and that color lies in every list. For even
   degree only one end is constrained; for odd degree the second contract part makes the two ends differ
   (`PG/PGExt.lean`, `PG/PGOddB.lean`).
7. Two hexagons, odd pentagon runs (`TH/`): the spider is the mixed-wheel spider (its legality needs only an even
   ring, `MW/MWLegal.lean`), plus a satellite part on the second hexagon S that shares no face with the spider, so
   it is legal too (`TH/THA.lean`). In a contracted coloring, every even ring position except S's private face has
   the hub's color B and S's two corners share a color y. Color S with s0, a color other than B, y and its private
   face's color, both wheel neighbors of S with the fourth color q, and the first hexagon with m, a color other than
   B, q and its private face's color. The two pentagon-pair chains then run between ends m and q, which differ
   (`TH/THExt.lean`).
8. Two hexagons, odd hub degree (`TH2/`): a spider whose legs and feet are given by predicates (any ring parity,
   `TH2/T2A.lean`) plus a four-edge chain; legality reduces to eleven arithmetic conditions (`TH2.Good`,
   `TH2/T2B.lean`), checked for this word by omega (`TH2/T2Good.lean`). In a contracted coloring every foot has the
   hub's color B and the chain's two ring ends share a color z. With Y, X the colors of the two ring faces between
   them, color the second hexagon S and the pentagon after the chain with s (X if Y = B, otherwise the fourth color
   of B, Y, z), the two chain pentagons with z and B + z + s, the first hexagon with m (not B, not s, not its private
   face's color), and the two pentagon-pair chains between them (`TH2/T2Ext.lean`).

9. The wheel 6 5 6 5^(2k) (`TH3/`): the spider of step 7 without the chain (`TH3/W3Word.lean`, `TH3/W3Good.lean`).
   After a color shift, a contracted coloring read in the ring's order from one foot is a word
   `0 a 0 (y 0)^k b c` (`TH3/W3Main.lean`). The Kempe argument is the one of Franklin's wheel below, for every k at
   once: eight classes of such words, given as automata over segments of the word, are moved in three rounds of
   Kempe changes into the words of an extension automaton (`G0W`); `TH3/W3G0.lean` proves that every word that
   automaton accepts extends to the wheel, and `TH3/W3Ext.lean`, `TH3/W3Link.lean` turn that into ring traces of
   the configuration. `generators/GenW656.lean` defines the automata and classes; the solver
   `generators/GenKempe.lean` finds the certificates; the stub modules `Sym/G0W`, `Sym/W656*` and `Sym/WC*`
   rebuild them while Lean elaborates, and the kernel checks them.

Franklin's wheel (`Franklin/`) uses a different contract and a finite Kempe certificate over a regular language of
ring words (`Sym/`). Neither the certificate nor the automata are stored. `generators/GenFr.lean` defines the two
word automata of the Kempe statement; the solver `generators/GenKempe.lean` finds the certificate from them. The
modules `Sym/FrK*` and `Franklin/FrSymData.lean` are stubs that rebuild this data while Lean elaborates them, and the
kernel checks it.

## Build (Lean only)

`bash build.sh [WORKDIR]` (default `./_build`, not in git). No certificates or generated files are in git. It does
five things:
1. Fetches the pinned Mathlib cache and uses the port in `../../../upstream/lean-port`.
   `generators/GenTables.lean` (the same program as in Fan4) then writes `FourColorGeometry/GenTables.lean`, the
   witness tables of the 2-extension lemma (`Stromquist2Ext.lean`) and the pentagon table (`StromquistFan.lean`);
   the kernel re-checks them (`fc1`, `fc2`, `wpCheck_true`).
2. Copies in the `WinnMayer` sources of `../WinnMayer/src` (they are not duplicated here), then `src/`, and the
   generators of `../../Proofs/older/generators/leangen` and `generators/`.
3. Runs WinnMayer's generators (`../WinnMayer/gen/GenW5.lean` and the Winn part of `GenTrees.lean`) to write the
   WinnMayer files that Winn's lemma needs, then lets the generator write the solver input, the Kempe certificate and
   the automata text, and checks their md5 against `generated.md5`.
4. Builds the Kempe certificate modules of the wheel 6 5 6 5^(2k) one at a time (each Lean process needs up to
   about 5.5 GB), writes and checks the hub-7 bulk certificates (`Hub7/`, about 2.5 GB each), builds the A9
   certificate modules one at a time, then the root modules, and checks that
   `#print axioms` gives exactly the standard three for all seventeen theorems.
   The eleven class modules of the odd-hub game (`SymT/OddC/L*`) are also built one at a time.
5. Compiles each `controls/*.lean`. Each proves, in the kernel, that a mutated check returns `false`. The same
   claim stated as `true` must then fail, with `decide` evaluating it to false; anything else fails the script.

The WinnMayer sources carry their own copy of four lift modules (`WinnMayer/Lift/{EmbedLift, LiftCheck, LiftTransfer,
ShortContract}`). Here `src/WinnMayer/Lift/` replaces them by one-line re-exports of the `Lean632` modules, so the
build has a single copy.

Build of record with the odd-hub wheels, one odd run of pentagons (fresh copy, 4 cores shared with other jobs,
Mathlib cache present, port already built): 40.4 minutes wall time, peak memory 5.5 GB for one Lean process
(15.6 GB summed over parallel processes). The odd-hub wheels with hexagons only built in 28.0 minutes (16.1 GB summed).
Earlier build (fresh copy, 4 cores, Mathlib cache present, port already built), including WinnMayer's
generators, the gap wheel, all two-hexagon wheels, the hub-7 wheels and all of A9: 23.2 minutes wall
time, peak memory 5.5 GB for one Lean process (16.0 GB summed over parallel processes). An earlier build without the
gap, two-hexagon, hub-7 and 6 5 6 X wheels: 162 modules,
15.2 CPU-minutes, peak memory 5.1 GB for one Lean process (12.7 GB summed over parallel processes), 303 MB of
build output.

Negative controls:
- Ctl1FreeHexagon: the quiz tree of the wheel 6^6 does not accept an arbitrary hexagon.
- Ctl2OddHexagonWheel: in the odd wheel 6^5 the last hexagon would be a leg next to the first leg.
- Ctl3NoExemptions: without the hexagon exemptions the contract of the wheel 6 6 55 6 55 fails the lift check.
- Ctl4NotBlockWord: the wheel 6 5 6 5 5 fails the parity condition for block words.
- Ctl5GapWithoutZ: without the second contract part, the odd gap-wheel extension is not a proper coloring at hub
  degree 5.
- Ctl6TwoSixWithoutSatellite: without the satellite (the second hexagon's two corners may differ), the two-hexagon
  extension is not a proper coloring for the wheel 6 5 5 5 6 5; with the corners equal it is.
- Ctl7TwoSixOddWithoutChain: without the chain (its two ring ends may differ), the odd two-hexagon extension is not
  a proper coloring for the wheel 6 6 5 5 5; with the ends equal it is.
- Hub-7 bulk control (in build.sh): the same writer's certificate for the all-hexagon wheel 7:6^7 (`Hub7/Ctl.lean`)
  must be rejected by the kernel at `contractCheck` (module `RedXC`, theorem `hctr`).
- Bulk control (in build.sh): the same writer's certificate for the all-hexagon wheel 6:6^6 (ring 12,
  `hX` in `Ring14/Configs.lean`, not D-reducible) must be rejected by the kernel at `contractCheck` (module
  `Ring14.RedX`, theorem `hctr`).
- Ctl8SixFiveSixNeedsKempe: for the wheel 6 5 6 5 5 5 5 (hub 7) the contract word 0 3 0 3 0 3 0 2 3 is not accepted
  by the extension automaton (it needs Kempe changes), but it is a contract word that the Kempe theorem covers.
- Ctl10OddHubWrongClass: dropping a landing class (or the whole skip step) from any of seven classes of the odd-hub
  game makes the solver LOSE (the full landing sets WIN), and the kernel label checks reject class 5's W with class
  2's automaton and class 10's G with class 8's landing classes.

Files: `src/FourColorGeometry/MW/` (18 files), `src/FourColorGeometry/PG/` (12 files), `src/FourColorGeometry/TH/` (5 files), `src/FourColorGeometry/TH2/` (8 files), `src/FourColorGeometry/TH3/` (8 files) and
`src/FourColorGeometry/Franklin/` (14 files) are new, as are the
four stub modules `src/FourColorGeometry/Sym/FrK*`, the stub modules `Sym/G0W`, `Sym/W656*`, `Sym/WC*` and
`generators/GenFr.lean`, `generators/GenNfa.lean`, `generators/GenW656.lean`, `generators/GenW656Cmd.lean`. The
modules `Sym/Join*` come from the n−3 fan package. The rest of `src/` holds supporting files they import and that other
packages also ship (Stromquist*, ValencyLowering*, Fan/, F7/, H6/, Sym/, Lean632/).

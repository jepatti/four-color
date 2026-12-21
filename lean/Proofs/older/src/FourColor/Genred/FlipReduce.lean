-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Genred.FlipUnflip
import FourColor.Lean632.EmbedLift
import FourColor.Lean632.LemmaB4
import FourColor.Lean632.ShortContract
import FourColor.Genred.FlipRing

/-!
# Flip, then contract: a reducibility step for non-sparse contracts

The port's `not_embed_reducible` contracts a *sparse* (node-simple) set of
E-links of the configuration inside a minimal counter-example `Gm`.  Franklin's
even fan merge is not sparse: it contracts all three sides of one triangle.
Route 1: flip one E-link `dm` of that triangle first.  In `Gm.flip dm` the
remaining contract `cc` can be sparse; contract it there, color by minimality
(the flipped map has as many darts as `Gm`, so the contracted one is smaller),
and read the coloring back on `Gm` (`FlipOK.ccColoring_unflip`), where it is a
contract coloring for `dc :: cc` (or for `cc`).  The configuration's ring trace
of that coloring is then handled exactly as in the port, by Kempe coclosure.

Main results (all LEAN-PROVEN, no sorry; standard axioms):
* `ccColorable_flip`: a contract of the flipped minimal counter-example with no
  contract ring has a contract coloring.
* `not_embed_of_ccColoring`: GENERAL TOOL, the tail of `not_embed_reducible`
  for any contract coloring of `Gm` whose contract comes from an off-ring
  contract of the configuration with Kempe coclosure, however the coloring was
  obtained.
* `not_embed_reducible_flip`: the flip-then-contract reduction step.

Open (hypotheses of `not_embed_reducible_flip`, the geometry): the flip is legal
at the image dart (`FlipOK`, two different faces at the new edge's ends) and the
contract has no contract ring in the flipped map (`hnoring`).
-/

set_option autoImplicit false

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm
open private ccColorable_aux from FourColor.Contract

section FlipColor

universe u
variable {D : Type u} [Finite D] [DecidableEq D] {G : Hypermap D} {d : D}

/-- **Contracting inside the flipped minimal counter-example.**  If `G` is a
minimal counter-example, the flip at `d` is legal and `cc` has no contract
ring in `G.flip d`, then `G.flip d` has a contract coloring for `cc`. -/
theorem MinimalCounterExample.ccColorable_flip (hmin : G.MinimalCounterExample)
    (hf : G.FlipOK d) (hab : ¬ G.CFace (G.fa1 d) (G.fb1 d)) {cc : List D}
    (hne1 : 1 ≤ cc.length) (hno : ∀ q, ¬ (G.flip d).ContractRing cc q) :
    (G.flip d).CcColorable cc := by
  have : Fintype D := Fintype.ofFinite D
  have hgeo : (G.flip d).PlanarBridgelessPlainPrecubic := hf.pbpp hmin.base hab
  have hne : cc.length ≠ 0 := by omega
  have hif : (if cc.length = 0 then (0 : ℕ) else 1) = 1 := by simp [hne]
  refine ccColorable_aux (nG := Nat.card D) ?_ cc.length (G.flip d) cc hgeo le_rfl ?_ hno
  · intro E _ H hgeo' hlt
    exact hmin.minimal H hgeo' hlt
  · rw [hif]; omega

/-- **The flipped coloring read back on `G`**: `G` has a contract coloring
for `d :: cc` or for `cc`. -/
theorem MinimalCounterExample.ccColorable_flip_back (hmin : G.MinimalCounterExample)
    (hf : G.FlipOK d) (hab : ¬ G.CFace (G.fa1 d) (G.fb1 d)) {cc : List D}
    (hne1 : 1 ≤ cc.length) (hno : ∀ q, ¬ (G.flip d).ContractRing cc q)
    (hd : d ∉ G.insertE cc) :
    G.CcColorable (d :: cc) ∨ G.CcColorable cc := by
  obtain ⟨k, hk⟩ := hmin.ccColorable_flip hf hab hne1 hno
  have := hf.ccColoring_unflip hmin.plain hk hd
  by_cases he : k (G.fa2 d) = k (G.fb2 d)
  · exact Or.inl ⟨_, this.1 he⟩
  · exact Or.inr ⟨_, this.2 he⟩

end FlipColor

section EmbedFlip

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- **GENERAL TOOL: the coloring half of `not_embed_reducible`.**  Any contract
coloring of the minimal counter-example for the image of an off-ring contract
`cc` of the configuration, with the configuration's Kempe coclosure for `cc`,
gives a four-coloring of `Gm`: contradiction.  How `k` was obtained (sparse
contract, lift, flip) does not matter. -/
theorem not_embed_of_ccColoring (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc)
    (hcocl : ∀ et : List Color, Gc.CcRingTrace cc rc.reverse et →
      KempeCoclosure (Gc.RingTrace rc.reverse) et)
    {k : Dm → Color} (hk : Gm.CcColoring (cc.map (embed Gc Gm rc h)) k) : False := by
  classical
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hbridgem : Gm.Bridgeless := hmin.bridgeless
  have hconnm : Gm.Connected := hmin.connected
  have hBm : Gm.BirkhoffRings := hmin.birkhoffRings
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hpentm : Gm.Pentagonal := hmin.pentagonal
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
  obtain ⟨et, hetc, hetr⟩ :=
    embed_contract_off hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre hinj
      hoff hk
  obtain ⟨et', hetc', hetr'⟩ := hcocl et hetc _
    (embed_closure hemb hplanm hplainm hcubm hpre hinj) hetr
  obtain ⟨kc, hkc, hetceq⟩ := hetc'
  obtain ⟨kr, hkr, hetreq⟩ := hetr'
  refine hmin.noncolorable ?_
  refine ((embed_patch hemb hplainm hcubm hpre hinj).colorable_patch).mpr
    ⟨trace ((embdRing Gc rc hemb).map (fun u => kc (embd rc u))),
      ⟨fun u => kc (embd rc u), ⟨?_, ?_⟩, rfl⟩, ⟨kr, hkr, ?_⟩⟩
  · intro u
    change kc (embdEdge Gc rc u.1) ≠ kc u.1
    by_cases hu : Gc.edge u.1 ∈ rc
    · rw [embdEdge_of_mem hu, ← hkc.face (Gc.edge (Gc.node (Gc.edge u.1))), Gc.nodeK]
      exact hkc.edge u.1
    · rw [embdEdge_of_not_mem hu]
      exact hkc.edge u.1
  · intro u
    exact (hkc.cface ((cface_embd hemb).mp
      ((embedDisk Gc rc hemb).cface_face u))).symm
  · have hEc : (embdRing Gc rc hemb).map (fun u => kc (embd rc u))
        = (rc.map Gc.edge).map kc := by
      have h1 : (fun u => kc (embd rc u)) = kc ∘ (embd rc) := rfl
      rw [h1, ← List.map_map, map_embd_ring hemb]
    rw [hEc, ← trace_reverse]
    rw [map_reverse_ring_rotate hemb hkc.face, trace_rotate] at hetceq
    rw [List.map_rotate, trace_rotate, length_embr_ring hemb hinj] at hetreq
    exact (List.rotate_injective (rc.length - 1) (hetreq.symm.trans hetceq)).symm

/-- The image dart of `dc` is not in the image contract when `dc` is not in
the contract (both off the ring). -/
theorem embed_not_mem_insertE (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc) :
    embed Gc Gm rc h dc ∉ Gm.insertE (cc.map (embed Gc Gm rc h)) := by
  classical
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  rw [insertE_map_embed hemb hmin.plain hcubm hpre]
  intro hm
  obtain ⟨y, hy, hyd⟩ := List.mem_map.mp hm
  have hyoff : y ∉ rc := hoff y (by simp [hy])
  have hdoff : dc ∉ rc := hoff dc (by simp)
  have := embed_inj hemb hmin.planar hmin.plain hmin.bridgeless hmin.connected hcubm
    hmin.birkhoffRings hmin.pentagonal hpre hyoff hdoff hyd
  exact hdc (this ▸ hy)

/-- **Flip-then-contract reduction step.**  A configuration `Gc` with a dart
`dc` and a contract `cc` such that
* `dc :: cc` stays off the ring and `dc` is not itself contracted by `cc`,
* in the minimal counter-example, the flip at the image of `dc` is legal
  (`hflip`, `hab`) and the image of `cc` has no contract ring after the flip
  (`hnoring`: the geometric obligation),
* the contract ring traces for `dc :: cc` and for `cc` all lie in the Kempe
  coclosure of the ring traces of `Gc`,
cannot be embedded in a minimal counter-example. -/
theorem not_embed_reducible_flip [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length)
    (hflip : Gm.FlipOK (embed Gc Gm rc h dc))
    (hab : ¬ Gm.CFace (Gm.fa1 (embed Gc Gm rc h dc)) (Gm.fb1 (embed Gc Gm rc h dc)))
    (hnoring : ∀ q, ¬ (Gm.flip (embed Gc Gm rc h dc)).ContractRing
      (cc.map (embed Gc Gm rc h)) q)
    (hcocl : ∀ et : List Color,
      (Gc.CcRingTrace (dc :: cc) rc.reverse et ∨ Gc.CcRingTrace cc rc.reverse et) →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  have hd := embed_not_mem_insertE hemb hmin hpre hoff hdc
  rcases hmin.ccColorable_flip_back hflip hab (by rw [List.length_map]; exact hne1)
      hnoring hd with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact not_embed_of_ccColoring hemb hmin hpre hoff (fun et het => hcocl et (Or.inl het))
      (cc := dc :: cc) (by simpa using hk)
  · exact not_embed_of_ccColoring hemb hmin hpre
      (fun x hx => hoff x (by simp only [insertE_cons, List.mem_cons]; exact Or.inr (Or.inr hx)))
      (fun et het => hcocl et (Or.inr het)) hk

/-- **Flip-then-contract reduction step, configuration-side hypotheses.**  The
legality of the flip in `Gm` is derived from checkable facts about `Gc`:
`dc`'s E-link is not a loop (`hsp1`), and the two faces at the ends of the new
E-link are different kernel faces of the configuration (`hkn`, `hnr`, `hcf`). -/
theorem not_embed_reducible_flip' [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length)
    (hsp1 : Gc.Sparse (Gc.insertE [dc]))
    (hkn : Gc.Kernel rc (Gc.node dc)) (hnr : Gc.node (Gc.edge dc) ∉ rc)
    (hcf : ¬ Gc.CFace (Gc.node dc) (Gc.node (Gc.edge dc)))
    (hnoring : ∀ q, ¬ (Gm.flip (embed Gc Gm rc h dc)).ContractRing
      (cc.map (embed Gc Gm rc h)) q)
    (hcocl : ∀ et : List Color,
      (Gc.CcRingTrace (dc :: cc) rc.reverse et ∨ Gc.CcRingTrace cc rc.reverse et) →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  classical
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hbridgem : Gm.Bridgeless := hmin.bridgeless
  have hconnm : Gm.Connected := hmin.connected
  have hBm : Gm.BirkhoffRings := hmin.birkhoffRings
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hpentm : Gm.Pentagonal := hmin.pentagonal
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
  have hd0 : dc ∉ rc := hoff dc (by simp)
  have hd1 : Gc.edge dc ∉ rc := hoff _ (by simp)
  -- no loop at the image dart
  have hsp := embed_sparse_off hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
    (cc := [dc]) (fun x hx => hoff x (by simp only [insertE_cons, insertE_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> simp)) hsp1
  have hnc : ¬ Gm.CNode (embed Gc Gm rc h dc) (Gm.edge (embed Gc Gm rc h dc)) := by
    simp only [List.map_cons, List.map_nil, insertE_cons, insertE_nil, Sparse,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsp
    exact hsp.1 _ rfl
  have hflip := flipOK_of_cubic hcubm hnc
  -- the two new neighbours are different faces
  have ha1 : Gm.fa1 (embed Gc Gm rc h dc) = embed Gc Gm rc h (Gc.node dc) :=
    (embedN hemb hplainm hcubm hpre hd0).symm
  have hb1 : Gm.fb1 (embed Gc Gm rc h dc) = embed Gc Gm rc h (Gc.node (Gc.edge dc)) := by
    rw [embedN hemb hplainm hcubm hpre hd1, embedE hemb hplainm hcubm hpre]; rfl
  have hab : ¬ Gm.CFace (Gm.fa1 (embed Gc Gm rc h dc)) (Gm.fb1 (embed Gc Gm rc h dc)) := by
    rw [ha1, hb1, cface_embed_iff hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
      hinj hkn hnr]
    exact hcf
  exact not_embed_reducible_flip hemb hmin hpre hoff hdc hne1 hflip hab hnoring hcocl

/-- **Flip-then-contract reduction step, with the no-contract-ring obligation
stated in the minimal counter-example itself** (no flipped map in the
hypotheses): (`hG`) every contract ring of the image contract in `Gm` runs
through the flipped E-link, and (`hP1`, `hP2`) the image contract has no
contract path between the two faces that the new E-link joins. -/
theorem not_embed_reducible_flip_G [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length)
    (hsp1 : Gc.Sparse (Gc.insertE [dc]))
    (hkn : Gc.Kernel rc (Gc.node dc)) (hnr : Gc.node (Gc.edge dc) ∉ rc)
    (hcf : ¬ Gc.CFace (Gc.node dc) (Gc.node (Gc.edge dc)))
    (hG : ∀ q, Gm.ContractRing (cc.map (embed Gc Gm rc h)) q →
      embed Gc Gm rc h dc ∈ q ∨ Gm.fed (embed Gc Gm rc h dc) ∈ q)
    (hP1 : ∀ t, ¬ Gm.ContractPath (cc.map (embed Gc Gm rc h))
      (Gm.fb1 (embed Gc Gm rc h dc)) (Gm.fa1 (embed Gc Gm rc h dc)) t)
    (hP2 : ∀ t, ¬ Gm.ContractPath (cc.map (embed Gc Gm rc h))
      (Gm.fa1 (embed Gc Gm rc h dc)) (Gm.fb1 (embed Gc Gm rc h dc)) t)
    (hcocl : ∀ et : List Color,
      (Gc.CcRingTrace (dc :: cc) rc.reverse et ∨ Gc.CcRingTrace cc rc.reverse et) →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  classical
  have : Fintype Dm := Fintype.ofFinite Dm
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  -- the flip is legal (same derivation as in `not_embed_reducible_flip'`)
  have hd0 : dc ∉ rc := hoff dc (by simp)
  have hsp := embed_sparse_off hemb hmin.planar hmin.plain hmin.bridgeless hmin.connected hcubm
    hmin.birkhoffRings hmin.pentagonal hpre
    (cc := [dc]) (fun x hx => hoff x (by simp only [insertE_cons, insertE_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> simp)) hsp1
  have hnc : ¬ Gm.CNode (embed Gc Gm rc h dc) (Gm.edge (embed Gc Gm rc h dc)) := by
    simp only [List.map_cons, List.map_nil, insertE_cons, insertE_nil, Sparse,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsp
    exact hsp.1 _ rfl
  have hflip := flipOK_of_cubic hcubm hnc
  have hd := embed_not_mem_insertE hemb hmin hpre hoff hdc
  have hnoring := hflip.noContractRing_flip hmin.plain hd hG hP1 hP2
  exact not_embed_reducible_flip' hemb hmin hpre hoff hdc hne1 hsp1 hkn hnr hcf hnoring hcocl

/-- **Flip-then-contract reduction step, final form.**  When the two other
E-links at the node of `dc` are contracted (`hn1`, `hn2`; Franklin's triangle),
only contract colorings for `dc :: cc` can occur, so the coclosure is needed
for `dc :: cc` alone: exactly the non-sparse contract whose colorings the flip
makes available. -/
theorem not_embed_reducible_flip_N [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length)
    (hsp1 : Gc.Sparse (Gc.insertE [dc]))
    (hkn : Gc.Kernel rc (Gc.node dc)) (hnr : Gc.node (Gc.edge dc) ∉ rc)
    (hcf : ¬ Gc.CFace (Gc.node dc) (Gc.node (Gc.edge dc)))
    (hn1 : Gc.node dc ∈ Gc.insertE cc) (hn2 : Gc.node (Gc.node dc) ∈ Gc.insertE cc)
    (hG : ∀ q, Gm.ContractRing (cc.map (embed Gc Gm rc h)) q →
      embed Gc Gm rc h dc ∈ q ∨ Gm.fed (embed Gc Gm rc h dc) ∈ q)
    (hP1 : ∀ t, ¬ Gm.ContractPath (cc.map (embed Gc Gm rc h))
      (Gm.fb1 (embed Gc Gm rc h dc)) (Gm.fa1 (embed Gc Gm rc h dc)) t)
    (hP2 : ∀ t, ¬ Gm.ContractPath (cc.map (embed Gc Gm rc h))
      (Gm.fa1 (embed Gc Gm rc h dc)) (Gm.fb1 (embed Gc Gm rc h dc)) t)
    (hcocl : ∀ et : List Color, Gc.CcRingTrace (dc :: cc) rc.reverse et →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  have hd0 : dc ∉ rc := hoff dc (by simp)
  have hn3 : Gc.node (Gc.node (Gc.node dc)) = dc :=
    hemb.base.base.base.base.quasicubic.node_node_node hd0
  refine not_embed_reducible_flip_G hemb hmin hpre hoff hdc hne1 hsp1 hkn hnr hcf hG hP1 hP2 ?_
  rintro et (het | ⟨k, hk, -⟩)
  · exact hcocl et het
  · exact absurd (ccColoring_node_closed hk hn3 hn1 hn2) hdc

/-- A sparse off-ring contract with Lemma B's condition has no contract ring in
the minimal counter-example (the port's argument, as packaged by LemmaB4 and
ShortContract). -/
theorem no_contractRing_B4 (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc) (hsp : Gc.Sparse (Gc.insertE cc))
    (hnl : Gc.NoLongLiftB₄ rc cc) :
    ∀ q, ¬ Gm.ContractRing (cc.map (embed Gc Gm rc h)) q := fun q hq =>
  no_short_contractRing hmin hmin.birkhoffRings
    (embed_sparse_off hemb hmin.planar hmin.plain hmin.bridgeless hmin.connected
      hmin.plainCubicPentagonal.base.cubic hmin.birkhoffRings hmin.pentagonal hpre hoff hsp) hq
    (contractRing_le_four_B₄ hemb hmin hpre hoff hsp hnl hq)

/-- **Flip-then-contract reduction, every hypothesis on the configuration.**
`dc` is the triangle side to flip; `cc` contracts the two other sides of its node
(`hn1`, `hn2`) and the rest of the merge.  The ring obligations are met by three
node-simple sub-contracts with Lemma B's condition: `ccA` (drop the side at
`node (node dc)`), `ccB` (drop the side at `node dc`) and `ccC` (drop both, add
`dc`).  The coclosure is only needed for the non-sparse contract `dc :: cc`. -/
theorem not_embed_reducible_flip_cfg [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {dc : Dc} {cc ccA ccB ccC : List Dc}
    (hoff : ∀ x ∈ Gc.insertE (dc :: cc), x ∉ rc) (hdc : dc ∉ Gc.insertE cc)
    (hne1 : 1 ≤ cc.length)
    (hsp1 : Gc.Sparse (Gc.insertE [dc])) (hsp2 : Gc.Sparse (Gc.insertE [Gc.node dc]))
    (hkn : Gc.Kernel rc (Gc.node dc)) (hnr : Gc.node (Gc.edge dc) ∉ rc)
    (hcf : ¬ Gc.CFace (Gc.node dc) (Gc.node (Gc.edge dc)))
    (hn1 : Gc.node dc ∈ Gc.insertE cc) (hn2 : Gc.node (Gc.node dc) ∈ Gc.insertE cc)
    (hb2r : Gc.node (Gc.node (Gc.edge dc)) ∉ rc)
    (hb2c : Gc.node (Gc.node (Gc.edge dc)) ∉ Gc.insertE cc)
    (hoffA : ∀ x ∈ Gc.insertE ccA, x ∉ rc) (hspA : Gc.Sparse (Gc.insertE ccA))
    (hnlA : Gc.NoLongLiftB₄ rc ccA)
    (hoffB : ∀ x ∈ Gc.insertE ccB, x ∉ rc) (hspB : Gc.Sparse (Gc.insertE ccB))
    (hnlB : Gc.NoLongLiftB₄ rc ccB)
    (hoffC : ∀ x ∈ Gc.insertE ccC, x ∉ rc) (hspC : Gc.Sparse (Gc.insertE ccC))
    (hnlC : Gc.NoLongLiftB₄ rc ccC)
    (hA : ∀ y ∈ Gc.insertE cc, y ≠ Gc.node (Gc.node dc) →
      y ≠ Gc.edge (Gc.node (Gc.node dc)) → y ∈ Gc.insertE ccA)
    (hB : ∀ y ∈ Gc.insertE cc, y ≠ Gc.node dc → y ≠ Gc.edge (Gc.node dc) → y ∈ Gc.insertE ccB)
    (hC : ∀ y ∈ Gc.insertE cc, y ≠ Gc.node dc → y ≠ Gc.edge (Gc.node dc) →
      y ≠ Gc.node (Gc.node dc) → y ≠ Gc.edge (Gc.node (Gc.node dc)) → y ∈ Gc.insertE ccC)
    (hCd : dc ∈ Gc.insertE ccC)
    (hcocl : ∀ et : List Color, Gc.CcRingTrace (dc :: cc) rc.reverse et →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  classical
  have : Fintype Dm := Fintype.ofFinite Dm
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hbridgem : Gm.Bridgeless := hmin.bridgeless
  have hconnm : Gm.Connected := hmin.connected
  have hBm : Gm.BirkhoffRings := hmin.birkhoffRings
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hpentm : Gm.Pentagonal := hmin.pentagonal
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  set E := embed Gc Gm rc h with hE
  have hmapI : ∀ l : List Dc, Gm.insertE (l.map E) = (Gc.insertE l).map E :=
    fun l => insertE_map_embed hemb hplainm hcubm hpre l
  have hinjE : ∀ {x y : Dc}, x ∉ rc → y ∉ rc → E x = E y → x = y := fun hx hy e =>
    embed_inj hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre hx hy e
  have hccoff : ∀ y ∈ Gc.insertE cc, y ∉ rc := fun y hy => hoff y (by
    simp only [insertE_cons, List.mem_cons]; exact Or.inr (Or.inr hy))
  have hd0 : dc ∉ rc := hoff dc (by simp)
  have hd1 : Gc.edge dc ∉ rc := hoff _ (by simp)
  have hn1r : Gc.node dc ∉ rc := hccoff _ hn1
  have hn2r : Gc.node (Gc.node dc) ∉ rc := hccoff _ hn2
  have he2r : Gc.edge (Gc.node (Gc.node dc)) ∉ rc := hccoff _ (edge_mem_insertE' hplainc hn2)
  have he1r : Gc.edge (Gc.node dc) ∉ rc := hccoff _ (edge_mem_insertE' hplainc hn1)
  -- images of the node darts
  have ea1 : Gm.node (E dc) = E (Gc.node dc) := (embedN hemb hplainm hcubm hpre hd0).symm
  have ea2 : Gm.node (E (Gc.node dc)) = E (Gc.node (Gc.node dc)) :=
    (embedN hemb hplainm hcubm hpre hn1r).symm
  have eb2 : Gm.fb2 (E dc) = E (Gc.node (Gc.node (Gc.edge dc))) := by
    show Gm.node (Gm.node (Gm.edge (E dc))) = _
    rw [← embedE hemb hplainm hcubm hpre, ← embedN hemb hplainm hcubm hpre hd1,
      ← embedN hemb hplainm hcubm hpre hnr]
  -- the flip is legal
  have hsp := embed_sparse_off hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
    (cc := [dc]) (fun x hx => hoff x (by simp only [insertE_cons, insertE_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢; rcases hx with rfl | rfl <;> simp)) hsp1
  have hnc : ¬ Gm.CNode (E dc) (Gm.edge (E dc)) := by
    simp only [List.map_cons, List.map_nil, insertE_cons, insertE_nil, Sparse,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsp
    exact hsp.1 _ rfl
  have hflip := flipOK_of_cubic hcubm hnc
  -- no loop at the node's second dart
  have hsp' := embed_sparse_off hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
    (cc := [Gc.node dc]) (fun x hx => by
      simp only [insertE_cons, insertE_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hn1r
      · exact he1r) hsp2
  rw [← hE] at hsp'
  have hl : Gm.edge (Gm.node (E dc)) ≠ Gm.node (Gm.node (E dc)) := by
    intro e
    simp only [List.map_cons, List.map_nil, insertE_cons, insertE_nil, Sparse,
      List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsp'
    apply hsp'.1 _ rfl
    rw [← ea1, e]
    exact (Perm.SameCycle.refl _ _).apply_right
  -- the image contract
  have hd := embed_not_mem_insertE hemb hmin hpre hoff hdc
  have ha1m : Gm.fa1 (E dc) ∈ Gm.insertE (cc.map E) := by
    show Gm.node (E dc) ∈ _
    rw [ea1, hmapI]; exact List.mem_map_of_mem hn1
  have hb2m : Gm.fb2 (E dc) ∉ Gm.insertE (cc.map E) := by
    rw [eb2, hmapI]
    intro hm
    obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm
    exact hb2c (hinjE (hccoff y hy) hb2r hye ▸ hy)
  -- every contract ring of the image runs through the flipped E-link
  have eE : ∀ x : Dc, E (Gc.edge x) = Gm.edge (E x) := fun x => embedE hemb hplainm hcubm hpre x
  have hAm : ∀ z ∈ Gm.insertE (cc.map E), z ≠ Gm.node (Gm.node (E dc)) →
      z ≠ Gm.edge (Gm.node (Gm.node (E dc))) → z ∈ Gm.insertE (ccA.map E) := by
    intro z hz n1 n2
    rw [hmapI] at hz ⊢
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    refine List.mem_map_of_mem (hA y hy (fun e => n1 ?_) (fun e => n2 ?_))
    · rw [e, ea1, ea2]
    · rw [e, ea1, ea2, eE]
  have hBm' : ∀ z ∈ Gm.insertE (cc.map E), z ≠ Gm.node (E dc) →
      z ≠ Gm.edge (Gm.node (E dc)) → z ∈ Gm.insertE (ccB.map E) := by
    intro z hz n1 n2
    rw [hmapI] at hz ⊢
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    refine List.mem_map_of_mem (hB y hy (fun e => n1 ?_) (fun e => n2 ?_))
    · rw [e, ea1]
    · rw [e, ea1, eE]
  have hCm : ∀ z ∈ Gm.insertE (cc.map E), z ≠ Gm.node (E dc) →
      z ≠ Gm.edge (Gm.node (E dc)) → z ≠ Gm.node (Gm.node (E dc)) →
      z ≠ Gm.edge (Gm.node (Gm.node (E dc))) → z ∈ Gm.insertE (ccC.map E) := by
    intro z hz n1 n2 n3 n4
    rw [hmapI] at hz ⊢
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    refine List.mem_map_of_mem (hC y hy (fun e => n1 ?_) (fun e => n2 ?_) (fun e => n3 ?_)
      (fun e => n4 ?_))
    · rw [e, ea1]
    · rw [e, ea1, eE]
    · rw [e, ea1, ea2]
    · rw [e, ea1, ea2, eE]
  have hCdm : E dc ∈ Gm.insertE (ccC.map E) := by
    rw [hmapI]; exact List.mem_map_of_mem hCd
  have hG : ∀ q, Gm.ContractRing (cc.map E) q → E dc ∈ q ∨ Gm.fed (E dc) ∈ q :=
    contractRing_avoid (G := Gm) (d := E dc) hplainm hbridgem rfl rfl
      (hcubm.node_node_node _) hl hAm hBm' hCm hCdm
      (no_contractRing_B4 hemb hmin hpre hoffA hspA hnlA)
      (no_contractRing_B4 hemb hmin hpre hoffB hspB hnlB)
      (no_contractRing_B4 hemb hmin hpre hoffC hspC hnlC)
  have hnoring := hflip.noContractRing_flip' hplainm hbridgem hd ha1m hb2m hG
  have hab : ¬ Gm.CFace (Gm.fa1 (E dc)) (Gm.fb1 (E dc)) := by
    have hinj : Function.Injective (embdd Gc Gm rc h) :=
      embdd_inj hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
    have hb1 : Gm.fb1 (E dc) = E (Gc.node (Gc.edge dc)) := by
      show Gm.node (Gm.edge (E dc)) = _
      rw [← embedE hemb hplainm hcubm hpre, ← embedN hemb hplainm hcubm hpre hd1]
    show ¬ Gm.CFace (Gm.node (E dc)) _
    rw [ea1, hb1, cface_embed_iff hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
      hinj hkn hnr]
    exact hcf
  refine not_embed_reducible_flip hemb hmin hpre hoff hdc hne1 hflip hab hnoring ?_
  have hn3 : Gc.node (Gc.node (Gc.node dc)) = dc :=
    hemb.base.base.base.base.quasicubic.node_node_node hd0
  rintro et (het | ⟨k, hk, -⟩)
  · exact hcocl et het
  · exact absurd (ccColoring_node_closed hk hn3 hn1 hn2) hdc

end EmbedFlip

end Hypermap
end FourColor

#print axioms FourColor.Hypermap.not_embed_reducible_flip
#print axioms FourColor.Hypermap.FlipOK.ccColoring_unflip
#print axioms FourColor.Hypermap.not_embed_reducible_flip'
#print axioms FourColor.Hypermap.not_embed_reducible_flip_G
#print axioms FourColor.Hypermap.not_embed_reducible_flip_N
#print axioms FourColor.Hypermap.not_embed_reducible_flip_cfg
#print axioms FourColor.Hypermap.FlipOK.noContractRing_flip

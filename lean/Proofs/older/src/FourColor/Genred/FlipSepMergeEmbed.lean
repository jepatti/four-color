-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Genred.FlipSepMerge
import FourColor.Genred.FlipTwoEmbed
import FourColor.Lean632.RingApart

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# One separating flip and one merging flip, through the embedding

The embedding half for the reducers G3, G4: flip `s`, flip `m`, contract the new
E-link at `m`.

* `CcRingTraceP`: contract ring traces of colorings with an arbitrary property `Q`
  (`CcRingTraceSep` is the case "separates every pair of a list"); the two embedding lemmas of
  `FlipTwoReduce` are restated for it.
* `not_embed_reducible_flip_sep_merge_core`: the reduction, with the face separations and the
  absence of a contract ring given in the minimal counter-example.
* `not_embed_reducible_flip_sep_merge_K`: **every hypothesis on the configuration.**  The
  merge is legal because (Birkhoff) a face adjacent to both ends of an E-link of the minimal
  counter-example is one of the two faces at its nodes (`adj_both_ends`), and near faces of the
  configuration with a common image are the same face (`cface_of_near2`).
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm
open private edge_mem_insertE from FourColor.Embed

section Defs
variable {D : Type*} (G : Hypermap D)

/-- Contract ring traces of contract colorings with the property `Q`. -/
def CcRingTraceP (cc r : List D) (Q : (D → Color) → Prop) (et : List Color) : Prop :=
  ∃ k, G.CcColoring cc k ∧ Q k ∧ et = trace (r.map k)

variable {G}

theorem CcRingTraceP.ccRingTrace {cc r : List D} {Q : (D → Color) → Prop} {et : List Color}
    (h : G.CcRingTraceP cc r Q et) : G.CcRingTrace cc r et :=
  let ⟨k, hk, _, e⟩ := h; ⟨k, hk, e⟩

/-- The property of a coloring that the chord at `s` separates and the chord at `m` merges. -/
def SepMerge (G : Hypermap D) (s m : D) (k : D → Color) : Prop :=
  k (G.node s) ≠ k (G.node (G.edge s)) ∧ k (G.node m) = k (G.node (G.edge m))

end Defs

section EmbedP

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}

/-- `embed_contract_off`, remembering a property `Q` of the pulled-back coloring. -/
theorem embed_contract_off_P (hemb : Gc.Embeddable rc) (hplanm : Gm.Planar) (hplainm : Gm.Plain)
    (hbridgem : Gm.Bridgeless) (hconnm : Gm.Connected) (hcubm : Gm.Cubic)
    (hBm : Gm.BirkhoffRings) (hpentm : Gm.Pentagonal)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
    (hinj : Function.Injective (embdd Gc Gm rc h)) {cc : List Dc}
    (hoff : ∀ x ∈ Gc.insertE cc, x ∉ rc) {k : Dm → Color}
    (hk : Gm.CcColoring (cc.map (embed Gc Gm rc h)) k) {Q : (Dc → Color) → Prop}
    (hxy : Q (fun z => k (embed Gc Gm rc h z))) :
    ∃ et, Gc.CcRingTraceP cc rc.reverse Q et ∧
      embedCotrace Gc Gm rc h hemb hplainm hcubm hpre hinj et := by
  classical
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  have hk1face : ∀ z : Dc,
      k (embed Gc Gm rc h (Gc.face z)) = k (embed Gc Gm rc h z) :=
    fun z => (hk.cface (cface_embed hemb hplainm hcubm hpre hinj (Gc.cface_face z))).symm
  have hmapinsert : Gm.insertE (cc.map (embed Gc Gm rc h))
      = (Gc.insertE cc).map (embed Gc Gm rc h) :=
    insertE_map_embed hemb hplainm hcubm hpre cc
  have hk1cc : Gc.CcColoring cc (fun z => k (embed Gc Gm rc h z)) := by
    refine ⟨?_, hk1face⟩
    have key : ∀ z : Dc, z ∉ rc →
        (k (embed Gc Gm rc h (Gc.edge z)) = k (embed Gc Gm rc h z) ↔ z ∈ Gc.insertE cc) := by
      intro z hz
      rw [embedE hemb hplainm hcubm hpre z, hk.edge, hmapinsert]
      constructor
      · intro hm
        obtain ⟨y, hy, hyz⟩ := List.mem_map.mp hm
        rwa [embed_inj hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre
          (hoff y hy) hz hyz] at hy
      · intro hm
        exact List.mem_map.mpr ⟨z, hm, rfl⟩
    intro z
    by_cases hz : z ∈ rc
    · have hez : Gc.edge z ∉ rc := (edge_perimeter hemb z).resolve_left (not_not_intro hz)
      have h2 := key (Gc.edge z) hez
      rw [hplainc.edge_edge] at h2
      constructor
      · intro hcon
        have h4 := edge_mem_insertE hplainc (h2.mp hcon.symm)
        rwa [hplainc.edge_edge] at h4
      · intro hcon
        exact (h2.mpr (edge_mem_insertE hplainc hcon)).symm
    · exact key z hz
  refine ⟨trace ((rc.reverse).map (fun z => k (embed Gc Gm rc h z))),
    ⟨_, hk1cc, hxy, rfl⟩, ⟨fun w => k (embr Gc Gm rc h hemb w), ⟨?_, ?_⟩, ?_⟩⟩
  · intro w
    change k (Gm.edge (embr Gc Gm rc h hemb w)) ≠ k (embr Gc Gm rc h hemb w)
    intro hcon
    rw [hk.edge, hmapinsert] at hcon
    obtain ⟨y, hy, hyw⟩ := List.mem_map.mp hcon
    have hey : Gc.edge y ∈ Gc.insertE cc := edge_mem_insertE hplainc hy
    have heybc : Gc.edge y ∉ rc := hoff _ hey
    refine w.2 ⟨⟨y, hoff y hy⟩, ?_, hyw⟩
    intro hmem
    rw [mem_embd_ring_iff hemb] at hmem
    obtain ⟨z, hzrc, hzy⟩ := List.mem_map.mp hmem
    have hzy' : Gc.edge z = y := hzy
    exact heybc (by rw [← hzy', hplainc.edge_edge]; exact hzrc)
  · intro w
    exact (hk.cface ((embed_patch hemb hplainm hcubm hpre hinj).cface_hr w)).symm
  · rw [map_reverse_ring_eq hemb hinj hk1face]

/-- **The coloring half of reducibility, for colorings with a property `Q`.**  As
`not_embed_of_ccColoring`, but the coloring of `Gm` separates the images of `x` and `y`,
and the coclosure is only asked for the traces of such colorings. -/
theorem not_embed_of_ccColoring_P (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {cc : List Dc} {Q : (Dc → Color) → Prop}
    (hoff : ∀ z ∈ Gc.insertE cc, z ∉ rc)
    (hcocl : ∀ et : List Color, Gc.CcRingTraceP cc rc.reverse Q et →
      KempeCoclosure (Gc.RingTrace rc.reverse) et)
    {k : Dm → Color} (hk : Gm.CcColoring (cc.map (embed Gc Gm rc h)) k)
    (hxy : Q (fun z => k (embed Gc Gm rc h z))) : False := by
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
    embed_contract_off_P hemb hplanm hplainm hbridgem hconnm hcubm hBm hpentm hpre hinj
      hoff hk hxy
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



/-- **Flip `s`, flip `m`, contract the new E-link at `m`.**  The Kempe coclosure is needed
only for the contract ring traces of colorings that separate the chord at `s` and merge the
chord at `m`, in the four contract cases. -/
theorem not_embed_reducible_flip_sep_merge_core [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {s m : Dc}
    (hoffs : ∀ x ∈ Gc.flipSupp s, x ∉ rc) (hoffm : ∀ x ∈ Gc.flipSupp m, x ∉ rc)
    (hsps : Gc.Sparse (Gc.insertE [s])) (hspm : Gc.Sparse (Gc.insertE [m]))
    (ha : Gc.FlipApart s m)
    (habs : ¬ Gm.CFace (embed Gc Gm rc h (Gc.node s)) (embed Gc Gm rc h (Gc.node (Gc.edge s))))
    (habm : ¬ Gm.CFace (embed Gc Gm rc h (Gc.node m)) (embed Gc Gm rc h (Gc.node (Gc.edge m))))
    (hnoring : ∀ q, ¬ ((Gm.flip (embed Gc Gm rc h s)).flip (embed Gc Gm rc h m)).ContractRing
      [embed Gc Gm rc h m] q)
    (hcocl : ∀ et : List Color,
      (Gc.CcRingTraceP [] rc.reverse (Gc.SepMerge s m) et ∨
        Gc.CcRingTraceP [s] rc.reverse (Gc.SepMerge s m) et ∨
        Gc.CcRingTraceP [m] rc.reverse (Gc.SepMerge s m) et ∨
        Gc.CcRingTraceP [s, m] rc.reverse (Gc.SepMerge s m) et) →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  classical
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  set E := embed Gc Gm rc h with hE
  have ms0 : s ∈ Gc.flipSupp s := by simp [flipSupp]
  have ms3 : Gc.edge s ∈ Gc.flipSupp s := by simp [flipSupp, fed]
  have mm0 : m ∈ Gc.flipSupp m := by simp [flipSupp]
  have mm3 : Gc.edge m ∈ Gc.flipSupp m := by simp [flipSupp, fed]
  have offE : ∀ {d : Dc}, (∀ x ∈ Gc.flipSupp d, x ∉ rc) → ∀ x ∈ Gc.insertE [d], x ∉ rc := by
    intro d hd x hx
    simp only [insertE_cons, insertE_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hd _ (by simp [flipSupp])
    · exact hd _ (by simp [flipSupp, fed])
  -- the two flips are legal
  have legal : ∀ {d : Dc}, Gc.Sparse (Gc.insertE [d]) → (∀ x ∈ Gc.insertE [d], x ∉ rc) →
      Gm.FlipOK (E d) := by
    intro d hsp hoffd
    have hsp' := embed_sparse_off hemb hplanm hplainm hmin.bridgeless hmin.connected hcubm
      hmin.birkhoffRings hmin.pentagonal hpre (cc := [d]) hoffd hsp
    have hnc : ¬ Gm.CNode (E d) (Gm.edge (E d)) := by
      simp only [List.map_cons, List.map_nil, insertE_cons, insertE_nil, Sparse,
        List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsp'
      exact hsp'.1 _ rfl
    exact flipOK_of_cubic hcubm hnc
  have hfs : Gm.FlipOK (E s) := legal hsps (offE hoffs)
  have hfm : Gm.FlipOK (E m) := legal hspm (offE hoffm)
  -- the apexes are images
  have apex : ∀ {d : Dc}, d ∉ rc → Gc.edge d ∉ rc →
      Gm.fa1 (E d) = E (Gc.node d) ∧ Gm.fb1 (E d) = E (Gc.node (Gc.edge d)) := by
    intro d h0 h1
    refine ⟨(embedN hemb hplainm hcubm hpre h0).symm, ?_⟩
    rw [hE, embedN hemb hplainm hcubm hpre h1, embedE hemb hplainm hcubm hpre]; rfl
  obtain ⟨has, hbs⟩ := apex (hoffs _ ms0) (hoffs _ ms3)
  obtain ⟨ham, hbm⟩ := apex (hoffm _ mm0) (hoffm _ mm3)
  have hapart : Gm.FlipApart (E s) (E m) := embed_flipApart hemb hmin hpre hoffs hoffm ha
  -- color the twice flipped map with the new E-link at `m` contracted, and read it back
  obtain ⟨k, hk⟩ := hmin.ccColorable_flip2' hapart hfs hfm
    (by rw [has, hbs]; exact habs) (by rw [ham, hbm]; exact habm) (cc := [E m]) (by simp) hnoring
  obtain ⟨k', hcase, hne, heq⟩ := hapart.ccColoring_unflip_sep_merge hfs hfm hplainm hk
  rw [has, hbs] at hne
  rw [ham, hbm] at heq
  have hQ : Gc.SepMerge s m (fun z => k' (E z)) := ⟨hne, heq⟩
  have off0 : ∀ z ∈ Gc.insertE ([] : List Dc), z ∉ rc := by intro z hz; simp at hz
  have offS : ∀ z ∈ Gc.insertE [s], z ∉ rc := offE hoffs
  have offM : ∀ z ∈ Gc.insertE [m], z ∉ rc := offE hoffm
  have offSM : ∀ z ∈ Gc.insertE [s, m], z ∉ rc := by
    intro z hz
    simp only [insertE_cons, insertE_nil, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hoffs _ ms0
    · exact hoffs _ ms3
    · exact hoffm _ mm0
    · exact hoffm _ mm3
  rcases hcase with hc | hc | hc | hc
  · exact not_embed_of_ccColoring_P hemb hmin hpre off0
      (fun et het => hcocl et (Or.inl het)) (by simpa using hc) hQ
  · exact not_embed_of_ccColoring_P hemb hmin hpre offS
      (fun et het => hcocl et (Or.inr (Or.inl het))) (by simpa using hc) hQ
  · exact not_embed_of_ccColoring_P hemb hmin hpre offM
      (fun et het => hcocl et (Or.inr (Or.inr (Or.inl het)))) (by simpa using hc) hQ
  · exact not_embed_of_ccColoring_P hemb hmin hpre offSM
      (fun et het => hcocl et (Or.inr (Or.inr (Or.inr het)))) (by simpa using hc) hQ

/-- **Merge legality in the minimal counter-example**: the two faces joined by the new E-link
at `m` are not adjacent.  If they were, one of them would be adjacent to both ends of an E-link
at the node of `m`, hence (Birkhoff) be a face at one of its two nodes: either a face of the
flipped E-link itself, which bridgelessness forbids, or the image of the configuration face
`Z` across that E-link, which Lemma A turns into a face identity in the configuration. -/
theorem not_adj_merge (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {m : Dc}
    (hoffm : ∀ x ∈ Gc.flipSupp m, x ∉ rc)
    (hkA : Gc.Kernel rc m) (hoffZ : Gc.edge (Gc.node m) ∉ rc)
    (hDZ : ¬ Gc.CFace (Gc.node (Gc.edge m)) (Gc.node (Gc.edge (Gc.node m)))) :
    ¬ Gm.Adj (Gm.fb1 (embed Gc Gm rc h m)) (Gm.fa1 (embed Gc Gm rc h m)) := by
  classical
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  have hqc : Gc.Quasicubic rc := hemb.base.base.base.base.quasicubic
  set E := embed Gc Gm rc h with hE
  set d := E m with hd
  have m0 : m ∉ rc := hoffm _ (by simp [flipSupp])
  have m1 : Gc.node m ∉ rc := hoffm _ (by simp [flipSupp, fa1])
  have m3 : Gc.edge m ∉ rc := hoffm _ (by simp [flipSupp, fed])
  have ha1 : Gm.fa1 d = E (Gc.node m) := (embedN hemb hplainm hcubm hpre m0).symm
  have hb1 : Gm.fb1 d = E (Gc.node (Gc.edge m)) := by
    rw [hd, hE, embedN hemb hplainm hcubm hpre m3, embedE hemb hplainm hcubm hpre]; rfl
  rintro ⟨z, hz1, hz2⟩
  have hz2' : Gm.CFace (Gm.edge z) (Gm.fa1 d) := hz2
  -- adjacency the other way round
  have h1 : Gm.Adj (Gm.fa1 d) (Gm.fb1 d) := by
    refine ⟨Gm.edge z, hz2'.symm, ?_⟩
    show Gm.CFace (Gm.edge (Gm.edge z)) (Gm.fb1 d)
    rw [hplainm.edge_edge]; exact hz1.symm
  -- `edge (fa1 d)` lies in the face of `d`, which is adjacent to `fb1 d`
  have hcf : Gm.CFace (Gm.edge (Gm.fa1 d)) d := by
    have := Gm.cface_face (Gm.edge (Gm.node d)); rwa [Gm.nodeK] at this
  have hadj : Gm.Adj d (Gm.fb1 d) := by
    have := adj_edge_node (G := Gm) (Gm.edge d) (hcubm.node_node_node _)
    rwa [hplainm.edge_edge] at this
  have h2 : Gm.Adj (Gm.edge (Gm.fa1 d)) (Gm.fb1 d) := (adj_congr_left hcf _).mpr hadj
  rcases adj_both_ends hmin hmin.birkhoffRings h1 h2 with hc | hc
  · -- `fb1 d` in the face of `edge d`: a bridge at `fb1 d`
    have hc' : Gm.CFace (Gm.node (Gm.edge d)) (Gm.node (Gm.node d)) := hc
    have e1 : Gm.CFace (Gm.edge d) (Gm.node (Gm.node d)) := by
      have := Gm.cface_face (Gm.edge d)
      have hf : Gm.face (Gm.edge d) = Gm.node (Gm.node d) := by
        apply Gm.node.injective
        rw [Gm.edgeK, hcubm.node_node_node]
      rwa [hf] at this
    have e2 : Gm.CFace (Gm.edge (Gm.node (Gm.edge d))) (Gm.edge d) := by
      have := Gm.cface_face (Gm.edge (Gm.node (Gm.edge d))); rwa [Gm.nodeK] at this
    exact hmin.bridgeless (Gm.node (Gm.edge d)) ((hc'.trans e1.symm).trans e2.symm)
  · -- `fb1 d` in the face across the E-link at `fa1 d`: pull back by Lemma A
    have ez : Gm.node (Gm.edge (Gm.fa1 d)) = E (Gc.node (Gc.edge (Gc.node m))) := by
      rw [ha1, hE, embedN hemb hplainm hcubm hpre hoffZ, embedE hemb hplainm hcubm hpre]
    rw [hb1, ez] at hc
    have hA : Gc.Adj m (Gc.node (Gc.edge m)) := by
      have := adj_edge_node (G := Gc) (Gc.edge m) (hqc.node_node_node m3)
      rwa [hplainc.edge_edge] at this
    have hB : Gc.Adj m (Gc.node (Gc.edge (Gc.node m))) := by
      have hc0 : Gc.CFace (Gc.edge (Gc.node m)) m := by
        have := Gc.cface_face (Gc.edge (Gc.node m)); rwa [Gc.nodeK] at this
      exact (adj_congr_left hc0.symm _).mpr (adj_node_self hplainc _)
    exact hDZ (cface_of_near2 hemb hmin hpre hkA hA hB hc)

/-- **Flip `s`, flip `m`, contract the new E-link at `m`: every hypothesis on the
configuration.**

* `hkns`, `hcfs`, `hknm`, `hcfm`: each new E-link joins two different faces, one of them a
  kernel face;
* `hkA`, `hoffZ`, `hDZ`, `hC1`, `hC2`: the merge is legal (the merged faces are not adjacent,
  and are not the two faces joined by the new E-link at `s`);
* `hcocl`: Kempe coclosure for the traces of colorings separating at `s` and merging at `m`. -/
theorem not_embed_reducible_flip_sep_merge_K [DecidableEq Dm] (hemb : Gc.Embeddable rc)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z}) {s m : Dc}
    (hoffs : ∀ x ∈ Gc.flipSupp s, x ∉ rc) (hoffm : ∀ x ∈ Gc.flipSupp m, x ∉ rc)
    (hsps : Gc.Sparse (Gc.insertE [s])) (hspm : Gc.Sparse (Gc.insertE [m]))
    (ha : Gc.FlipApart s m)
    (hkns : Gc.Kernel rc (Gc.node s)) (hcfs : ¬ Gc.CFace (Gc.node s) (Gc.node (Gc.edge s)))
    (hknm : Gc.Kernel rc (Gc.node m)) (hcfm : ¬ Gc.CFace (Gc.node m) (Gc.node (Gc.edge m)))
    (hkA : Gc.Kernel rc m) (hoffZ : Gc.edge (Gc.node m) ∉ rc)
    (hDZ : ¬ Gc.CFace (Gc.node (Gc.edge m)) (Gc.node (Gc.edge (Gc.node m))))
    (hC1 : ¬ Gc.CFace (Gc.node m) (Gc.node s))
    (hC2 : ¬ Gc.CFace (Gc.node m) (Gc.node (Gc.edge s)))
    (hcocl : ∀ et : List Color,
      (Gc.CcRingTraceP [] rc.reverse (Gc.SepMerge s m) et ∨
        Gc.CcRingTraceP [s] rc.reverse (Gc.SepMerge s m) et ∨
        Gc.CcRingTraceP [m] rc.reverse (Gc.SepMerge s m) et ∨
        Gc.CcRingTraceP [s, m] rc.reverse (Gc.SepMerge s m) et) →
      KempeCoclosure (Gc.RingTrace rc.reverse) et) : False := by
  classical
  haveI : Fintype Dm := Fintype.ofFinite Dm
  have hplanm : Gm.Planar := hmin.planar
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hplanm hplainm hmin.bridgeless hmin.connected hcubm hmin.birkhoffRings
      hmin.pentagonal hpre
  set E := embed Gc Gm rc h with hE
  have s0 : s ∉ rc := hoffs _ (by simp [flipSupp])
  have s1 : Gc.node s ∉ rc := hoffs _ (by simp [flipSupp, fa1])
  have s3 : Gc.edge s ∉ rc := hoffs _ (by simp [flipSupp, fed])
  have s4 : Gc.node (Gc.edge s) ∉ rc := hoffs _ (by simp [flipSupp, fb1])
  have m0 : m ∉ rc := hoffm _ (by simp [flipSupp])
  have m3 : Gc.edge m ∉ rc := hoffm _ (by simp [flipSupp, fed])
  have m4 : Gc.node (Gc.edge m) ∉ rc := hoffm _ (by simp [flipSupp, fb1])
  have iff := fun {x w : Dc} (hk : Gc.Kernel rc x) (hw : w ∉ rc) =>
    cface_embed_iff hemb hplanm hplainm hmin.bridgeless hmin.connected hcubm hmin.birkhoffRings
      hmin.pentagonal hpre hinj hk hw
  have habs : ¬ Gm.CFace (E (Gc.node s)) (E (Gc.node (Gc.edge s))) :=
    fun hc => hcfs ((iff hkns s4).mp hc)
  have habm : ¬ Gm.CFace (E (Gc.node m)) (E (Gc.node (Gc.edge m))) :=
    fun hc => hcfm ((iff hknm m4).mp hc)
  -- legality of the flips in `Gm`, as in the core
  have offE : ∀ {d : Dc}, (∀ x ∈ Gc.flipSupp d, x ∉ rc) → ∀ x ∈ Gc.insertE [d], x ∉ rc := by
    intro d hd x hx
    simp only [insertE_cons, insertE_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact hd _ (by simp [flipSupp])
    · exact hd _ (by simp [flipSupp, fed])
  have legal : ∀ {d : Dc}, Gc.Sparse (Gc.insertE [d]) → (∀ x ∈ Gc.insertE [d], x ∉ rc) →
      Gm.FlipOK (E d) := by
    intro d hsp hoffd
    have hsp' := embed_sparse_off hemb hplanm hplainm hmin.bridgeless hmin.connected hcubm
      hmin.birkhoffRings hmin.pentagonal hpre (cc := [d]) hoffd hsp
    have hnc : ¬ Gm.CNode (E d) (Gm.edge (E d)) := by
      simp only [List.map_cons, List.map_nil, insertE_cons, insertE_nil, Sparse,
        List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hsp'
      exact hsp'.1 _ rfl
    exact flipOK_of_cubic hcubm hnc
  have hfs : Gm.FlipOK (E s) := legal hsps (offE hoffs)
  have hfm : Gm.FlipOK (E m) := legal hspm (offE hoffm)
  have has : Gm.fa1 (E s) = E (Gc.node s) := (embedN hemb hplainm hcubm hpre s0).symm
  have hbs : Gm.fb1 (E s) = E (Gc.node (Gc.edge s)) := by
    rw [hE, embedN hemb hplainm hcubm hpre s3, embedE hemb hplainm hcubm hpre]; rfl
  have ham : Gm.fa1 (E m) = E (Gc.node m) := (embedN hemb hplainm hcubm hpre m0).symm
  have hbm : Gm.fb1 (E m) = E (Gc.node (Gc.edge m)) := by
    rw [hE, embedN hemb hplainm hcubm hpre m3, embedE hemb hplainm hcubm hpre]; rfl
  have hapart : Gm.FlipApart (E s) (E m) := embed_flipApart hemb hmin hpre hoffs hoffm ha
  have hfm' : (Gm.flip (E s)).FlipOK (E m) := hapart.flipOK hfm
  -- the merge is legal
  have hN1 := not_adj_merge hemb hmin hpre hoffm hkA hoffZ hDZ
  have hN2 : ¬ Gm.CFace (Gm.fa1 (E m)) (Gm.fa1 (E s)) := by
    rw [ham, has]; exact fun hc => hC1 ((iff hknm s1).mp hc)
  have hN3 : ¬ Gm.CFace (Gm.fa1 (E m)) (Gm.fb1 (E s)) := by
    rw [ham, hbs]; exact fun hc => hC2 ((iff hknm s4).mp hc)
  have hg1 : (Gm.flip (E s)).PlanarBridgelessPlainPrecubic :=
    hfs.pbpp hmin.base (by rw [has, hbs]; exact habs)
  have hg2 : ((Gm.flip (E s)).flip (E m)).PlanarBridgelessPlainPrecubic :=
    hfm'.pbpp hg1 (fun hc => habm (by
      have := (hapart.cface_iff hfs hplainm).mp hc
      rwa [ham, hbm] at this))
  have hnoring : ∀ q, ¬ ((Gm.flip (E s)).flip (E m)).ContractRing [E m] q :=
    hfm'.noContractRing_flip_merge hg1.base.plain hg2.base.base.bridgeless
      (hapart.not_adj_flip hfs hplainm hN1 hN2 hN3)
  exact not_embed_reducible_flip_sep_merge_core hemb hmin hpre hoffs hoffm hsps hspm ha habs habm
    hnoring hcocl

end EmbedP

end Hypermap
end FourColor

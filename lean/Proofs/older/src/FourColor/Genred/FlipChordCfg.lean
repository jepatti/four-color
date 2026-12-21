import FourColor.Genred.FlipChordK
import FourColor.Genred.FlipCtr
import FourColor.Genred.FlipApex
import FourColor.Genred.FlipOKProg
import FourColor.Genred.FlipHybrid
import FourColor.Genred.FranklinDarts
import FourColor.Genred.EmbedDarts
import FourColor.Lean632.LiftCheckB4
import FourColor.Lean632.BulkLift

set_option autoImplicit false

/-!
# Flip-then-contract reducers as configuration statements

`not_embed_flipChord`: for a configuration program `cp = cp1.reverseAux [Y, Y]` whose seed
diagonal `dK` is the flipped edge, a contract index list `idx` (the same indices name the
contract of the flipped program `cpf = cp1.reverseAux [R 3, Y, Y]`), the configuration never
embeds in a minimal counterexample, given only DATA checks on `cp`:
* the contract of `cp` with `idx` is built (`cfctr`) and passes `liftCheckB4`;
* the single-edge contract at the last transversal index (`dK`'s edge mate) is built;
* the last index is not in `idx`;
* face data: the band `{A, B}` of the last entry, the two common neighbours `K0` (kernel) and
  `R0` (ring) of `A` and `B`, and `K0` outside the band of the contract;
* a chord certificate: a mask `K` of traces in the Kempe co-closure and `chordCheckK`.
The corner face `C` of `node dK` and `D` of `node (edge dK)` are each `K0` or `R0`; they differ
by `Seed.not_cface_apex` (FlipApex.lean).
-/

namespace FourColor
open Hypermap Bulk

section Band
variable {cp : CProg} (hcfg : ConfigProg cp)
include hcfg

/-- The band of a whole contract mask, as positions. -/
def bandM (cp : CProg) (mask : List Bool) : List Bool :=
  (ctrband cp mask).ring ++ (ctrband cp mask).kernel

theorem band_of_face_mask {mask : List Bool} (hml : mask.length = ctrmsize cp)
    {y : (cpmap cp).Dart}
    (hy : y ∈ (cpmap cp).map.insertE (listMask mask (ctrenum cp)))
    {q : ℕ} (hq : q < ((cpmap cp).cpring ++ cpker cp).length)
    (hyq : (cpmap cp).map.CFace y ((cpmap cp).cpring ++ cpker cp)[q]) :
    (bandM cp mask).getD q false = true := by
  have hprop := properCfMask_ctrband hcfg hml
  have hfb : (cpmap cp).map.Fband ((cpmap cp).map.insertE (listMask mask (ctrenum cp))) y :=
    ⟨y, hy, Equiv.Perm.SameCycle.refl _ _⟩
  obtain ⟨z, hz, hyz⟩ := (ctrband_correct hcfg hml y).mp hfb
  have hcm : cpmask (ctrband cp mask) cp
      = listMask (bandM cp mask) ((cpmap cp).cpring ++ cpker cp) := by
    rw [bandM, listMask_append _ _ (by rw [hprop.1, size_ring_cpmap])]
    rfl
  rw [hcm] at hz
  obtain ⟨p, hp, hbit, rfl⟩ := exists_of_mem_listMask _ _ hz
  rwa [pos_unique hcfg hq hp hyq hyz]

end Band

theorem sparse_pair_of_mem {D : Type*} {G : Hypermap D} {L : List D} (hL : G.Sparse L)
    {x y : D} (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) : G.Sparse [x, y] := by
  haveI : Std.Symm (fun a b => ¬ G.CNode a b) := ⟨fun a b h h' => h h'.symm⟩
  have := hL.forall hx hy hxy
  exact List.pairwise_pair.mpr this

section Main
variable (cp1 : CProg) (idx : List ℕ)

/-- The corner adjacencies, as adjacency-row bits. -/
theorem corner_bits {cp : CProg} (hcfg : ConfigProg cp) {x : (cpmap cp).Dart}
    (h3 : (cpmap cp).map.node ((cpmap cp).map.node ((cpmap cp).map.node x)) = x)
    {a b c : ℕ} (ha : IsP cp x a) (hb : IsP cp ((cpmap cp).map.edge x) b)
    (hc : IsP cp ((cpmap cp).map.node x) c) :
    (adjRow cp a).getD c false = true ∧ (adjRow cp c).getD b false = true := by
  set G := (cpmap cp).map
  constructor
  · exact adjRow_of_isP hcfg hc ha ⟨G.node x, Equiv.Perm.SameCycle.refl _ _, cface_edge_node G x⟩
  · have hb' : IsP cp (G.node (G.node x)) b := hb.congr (cface_edge_nn h3)
    exact adjRow_of_isP hcfg hb' hc
      ⟨G.node (G.node x), Equiv.Perm.SameCycle.refl _ _, cface_edge_node G (G.node x)⟩

/-- **A flip-then-contract configuration does not embed in a minimal counterexample.** -/
theorem not_embed_flipChord (h1 : ∀ s ∈ cp1, s.IsConfig) (m K : ℕ) (rows M : List (List Bool))
    (hcpc : ∃ cpc, cfctr (cp1.reverseAux [.Y, .Y])
      (List.replicate (cprsize (cp1.reverseAux [.Y, .Y])) false)
      (cfcontractMask ⟨false, idx, cp1.reverseAux [.Y, .Y]⟩) = some cpc)
    (hcpc1 : ∃ cpc, cfctr (cp1.reverseAux [.Y, .Y])
      (List.replicate (cprsize (cp1.reverseAux [.Y, .Y])) false)
      (cfcontractMask ⟨false, [ctrmsize (cp1.reverseAux [.Y, .Y]) - 1], cp1.reverseAux [.Y, .Y]⟩)
        = some cpc)
    (hbit1 : (ctrmask (cp1.reverseAux [.Y, .Y]) [ctrmsize (cp1.reverseAux [.Y, .Y]) - 1]).getD
      (ctrmsize (cp1.reverseAux [.Y, .Y]) - 1) false = true)
    (hB4 : liftCheckB4 ⟨false, idx, cp1.reverseAux [.Y, .Y]⟩ rows M = true)
    (hidx : ctrmsize (cp1.reverseAux [.Y, .Y]) - 1 ∉ idx)
    (hne : 1 ≤ (cfcontractMask ⟨false, idx, cp1.reverseAux [.Y, .Y]⟩).count true)
    (A B K0 R0 : ℕ)
    (hband : ∀ q, q < cprsize (cp1.reverseAux [.Y, .Y]) + cpksize (cp1.reverseAux [.Y, .Y]) →
      ((bandL (cp1.reverseAux [.Y, .Y]) (ctrmsize (cp1.reverseAux [.Y, .Y]) - 1)).getD q false
        = true ↔ q = A ∨ q = B))
    (hcomm : ∀ a b, (a = A ∧ b = B ∨ a = B ∧ b = A) → ∀ c,
      c < cprsize (cp1.reverseAux [.Y, .Y]) + cpksize (cp1.reverseAux [.Y, .Y]) →
      (adjRow (cp1.reverseAux [.Y, .Y]) a).getD c false = true →
      (adjRow (cp1.reverseAux [.Y, .Y]) c).getD b false = true → c = K0 ∨ c = R0)
    (hK0 : cprsize (cp1.reverseAux [.Y, .Y]) ≤ K0)
    (hfar : (bandM (cp1.reverseAux [.Y, .Y]) (ctrmask (cp1.reverseAux [.Y, .Y]) idx)).getD K0 false
      = false)
    (hsize : cprsize (cp1.reverseAux [.R 3, .Y, .Y]) = cprsize (cp1.reverseAux [.Y, .Y]))
    (hcf : cprsize (cp1.reverseAux [.Y, .Y]) = m + 1)
    (hknown : ∀ j, j < 3 ^ m → K.testBit j = true →
      KempeCoclosure ((cpmap (cp1.reverseAux [.Y, .Y])).map.RingTrace
        ((cpmap (cp1.reverseAux [.Y, .Y])).cpring.rotate 1)) (traceOf m j))
    (hchk : chordCheckK ⟨false, idx, cp1.reverseAux [.R 3, .Y, .Y]⟩ m K = true)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cpmap (cp1.reverseAux [.Y, .Y])).Dart → Dm}
    (hemb : (cpmap (cp1.reverseAux [.Y, .Y])).map.Embeddable
      (cpmap (cp1.reverseAux [.Y, .Y])).cpring.reverse)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cpmap (cp1.reverseAux [.Y, .Y])).map Gm h
      {z | (cpmap (cp1.reverseAux [.Y, .Y])).map.Kernel
        (cpmap (cp1.reverseAux [.Y, .Y])).cpring.reverse z}) : False := by
  classical
  set cp := cp1.reverseAux [.Y, .Y] with hcp
  set G := (cpmap cp).map with hG
  set rc := (cpmap cp).cpring.reverse with hrc
  set dc := injcp cp1 [.Y, .Y] (show (cpmap [.Y, .Y]).Dart from Seed.dg) with hdc
  set cfK : Config := ⟨false, idx, cp⟩ with hcfK
  set cff : Config := ⟨false, idx, cp1.reverseAux [.R 3, .Y, .Y]⟩ with hcff
  have hcfg : ConfigProg cp := ConfigProg.of_cfctr hcpc.choose_spec
  obtain ⟨hoffK, hspK, -⟩ := FourColor.contract_ctreeP_lift (cf := cfK) hcfg hcpc.choose_spec
  obtain ⟨-, hsp1L, -⟩ := FourColor.contract_ctreeP_lift
    (cf := ⟨false, [ctrmsize cp - 1], cp⟩) hcfg hcpc1.choose_spec
  have hnl := noLongLiftB4_of_check (cf := cfK) hcfg hB4
  let r := Seed.progRel cp1 h1
  have hd0 : dc ∉ rc := by rw [hrc, List.mem_reverse]; exact r.off1
  have hd1 : G.edge dc ∉ rc := by rw [hrc, List.mem_reverse]; exact r.off2
  have hplain : G.Plain := cpmap_plain hcfg.cubicProg
  have hee : ∀ x : (cpmap cp).Dart, G.edge (G.edge x) = x := (plain_iff.mp hplain).1
  have hqc := hemb.base.base.base.base.quasicubic
  -- the last transversal entry is the edge mate of dc
  obtain ⟨pre, hpreL⟩ := Seed.ctrenum_last cp1 h1
  have hlenE : (ctrenum cp).length = ctrmsize cp := length_ctrenum cp
  have hn : ctrmsize cp = pre.length + 1 := by rw [← hlenE, hpreL]; simp
  have hilt : ctrmsize cp - 1 < (ctrenum cp).length := by rw [hlenE]; omega
  have hlast : (ctrenum cp)[ctrmsize cp - 1] = G.edge dc := by
    rw [List.getElem_of_eq hpreL hilt]
    simp [hn]
    rfl
  -- faces of dc and edge dc
  have hband' : ∀ q, q < cprsize cp + cpksize cp →
      ((bandL cp (ctrmsize cp - 1)).getD q false = true ↔ q = A ∨ q = B) := hband
  obtain ⟨a, b, hab, hPa, hPb⟩ : ∃ a b, (a = A ∧ b = B ∨ a = B ∧ b = A) ∧
      IsP cp dc a ∧ IsP cp (G.edge dc) b := by
    rcases isP_ctrenum hcfg hilt hband' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [hlast, hee] at h2'; rw [hlast] at h1'
      exact ⟨B, A, Or.inr ⟨rfl, rfl⟩, h2', h1'⟩
    · rw [hlast, hee] at h2'; rw [hlast] at h1'
      exact ⟨A, B, Or.inl ⟨rfl, rfl⟩, h2', h1'⟩
  have hba : b = A ∧ a = B ∨ b = B ∧ a = A := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  obtain ⟨C, hC⟩ := isP_exists hcfg (G.node dc)
  obtain ⟨D, hD⟩ := isP_exists hcfg (G.node (G.edge dc))
  have hC2 : C = K0 ∨ C = R0 := by
    obtain ⟨b1, b2⟩ := corner_bits hcfg (hqc.node_node_node hd0) hPa hPb hC
    exact hcomm a b hab C (isP_lt hcfg hC) b1 b2
  have hD2 : D = K0 ∨ D = R0 := by
    have hPa' : IsP cp (G.edge (G.edge dc)) a := by rw [hee]; exact hPa
    obtain ⟨b1, b2⟩ := corner_bits hcfg (hqc.node_node_node hd1) hPb hPa' hD
    exact hcomm b a hba D (isP_lt hcfg hD) b1 b2
  -- shared hypotheses
  have hcc : ∀ x ∈ G.insertE (cfcontract cfK), x ∉ rc := hoffK
  have hoff : ∀ x ∈ G.insertE (dc :: cfcontract cfK), x ∉ rc := by
    intro x hx
    change x ∈ dc :: G.edge dc :: G.insertE (cfcontract cfK) at hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hd0
    · exact hd1
    · exact hcc x hx
  have hdcK : dc ∉ G.insertE (cfcontract cfK) := Seed.dK_notMem_insertE cp1 h1 false idx hidx
  have hne1 : 1 ≤ (cfcontract cfK).length := by rw [length_cfcontract]; exact hne
  have hsp1 : G.Sparse (G.insertE [dc]) := by
    have hm : G.edge dc ∈ cfcontract (⟨false, [ctrmsize cp - 1], cp⟩ : Config) := by
      rw [← hlast]; exact mem_listMask_of_getD _ _ _ hilt hbit1
    have hm1 : G.edge dc ∈ G.insertE (cfcontract (⟨false, [ctrmsize cp - 1], cp⟩ : Config)) :=
      (mem_insertE hplain).mpr ⟨_, hm, Equiv.Perm.SameCycle.refl _ _⟩
    have hm0 : dc ∈ G.insertE (cfcontract (⟨false, [ctrmsize cp - 1], cp⟩ : Config)) :=
      (mem_insertE hplain).mpr ⟨_, hm, ⟨1, by simp⟩⟩
    have hsL : G.Sparse (G.insertE (cfcontract (⟨false, [ctrmsize cp - 1], cp⟩ : Config))) := hsp1L
    have := sparse_pair_of_mem hsL hm0 hm1 (fun e => (plain_iff.mp hplain).2 dc e.symm)
    show G.Sparse [dc, G.edge dc]
    exact this
  have hfarOf : ∀ {y : (cpmap cp).Dart}, IsP cp y K0 →
      ∀ c ∈ G.insertE (cfcontract cfK), ¬ G.CFace y c := by
    intro y hy c hc hyc
    have hcP : IsP cp c K0 := hy.congr hyc
    obtain ⟨hq, hcq⟩ := hcP
    have := band_of_face_mask hcfg (length_ctrmask cp idx) hc hq hcq
    rw [hfar] at this; exact absurd this (by simp)
  have hmap : (cfcontract cff).map r.iso.e = cfcontract cfK :=
    Seed.map_cfcontract cp1 h1 false false idx
  have hcocl : ∀ et : List Color,
      (G.CcRingTraceNe (dc :: cfcontract cfK) rc.reverse (G.node dc) (G.node (G.edge dc)) et ∨
        G.CcRingTraceNe (cfcontract cfK) rc.reverse (G.node dc) (G.node (G.edge dc)) et) →
      KempeCoclosure (G.RingTrace rc.reverse) et := by
    intro et het
    rw [hrc, List.reverse_reverse] at het ⊢
    have hd : dc ∉ G.insertE ((cfcontract cff).map r.iso.e) := by rw [hmap]; exact hdcK
    exact chord_coclosure_known (cf := cfK) (cff := cff) r (Seed.flipOK_prog cp1 h1) hplain hd
      hsize m hcf K hknown hchk (hmap ▸ het)
  rcases hC2 with hCK | hCR
  · subst hCK
    have hkn : G.Kernel rc (G.node dc) := kernel_of_isP hcfg hC hK0
    have hnr : G.node (G.edge dc) ∉ rc := by
      rw [hrc, List.mem_reverse]; rw [hrc, List.mem_reverse] at hd1
      exact fun hm => hd1 ((Hypermap.mem_cpring_node_iff (G := G)).mp hm)
    exact not_embed_reducible_flip_chord_K hemb hmin hpre hoff hdcK hne1 hsp1 hspK hnl hkn hnr
      (Seed.not_cface_apex cp1 h1) (hfarOf hC) hcocl
  · rcases hD2 with hDK | hDR
    · subst hDK
      have hkn : G.Kernel rc (G.node (G.edge dc)) := kernel_of_isP hcfg hD hK0
      have hnr : G.node dc ∉ rc := by
        rw [hrc, List.mem_reverse]; rw [hrc, List.mem_reverse] at hd0
        exact fun hm => hd0 ((Hypermap.mem_cpring_node_iff (G := G)).mp hm)
      exact not_embed_reducible_flip_chord_K' hemb hmin hpre hoff hdcK hne1 hsp1 hspK hnl hkn hnr
        (fun hc => Seed.not_cface_apex cp1 h1 hc.symm) (hfarOf hD) hcocl
    · subst hCR; subst hDR
      exact Seed.not_cface_apex cp1 h1 (cface_of_isP hC hD)

end Main

end FourColor
#print axioms FourColor.not_embed_flipChord

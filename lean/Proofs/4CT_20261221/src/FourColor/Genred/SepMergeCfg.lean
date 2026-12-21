import FourColor.Lean632.LiftCheck
import FourColor.Genred.FlipSepMergeApex
import FourColor.Genred.FlipChordCfg
import FourColor.Genred.CtrCross

set_option autoImplicit false
set_option maxRecDepth 100000

/-!
# Separating-plus-merging flip configurations: the configuration layer

`not_embed_sepMergeCfg`: a configuration `cp1.reverseAux seedS` (hexagon seed) whose separating
flip `sD` and merging flip `mD` are certified by `not_embed_sepMerge'`
never embeds in a minimal counter-example, with every configuration fact reduced to data checks
on the program: single-index `cfctr` for the two flipped E-links (off ring, sparse), their band
positions, the common-neighbour sets of their ends from `adjRow`, and two orientation facts
(the kernel apex of each quad is an end of the other flipped edge).
-/

namespace FourColor
open Hypermap Bulk SepMerge

theorem not_embed_sepMergeCfg (cp1 : CProg) (h1 : ∀ s ∈ cp1, s.IsConfig)
    (hcpcS : ∃ cpc, cfctr (cp1.reverseAux seedS)
      (List.replicate (cprsize (cp1.reverseAux seedS)) false)
      (cfcontractMask ⟨false, [ctrmsize (cp1.reverseAux seedS) - 3], cp1.reverseAux seedS⟩)
        = some cpc)
    (hcpcM : ∃ cpc, cfctr (cp1.reverseAux seedS)
      (List.replicate (cprsize (cp1.reverseAux seedS)) false)
      (cfcontractMask ⟨false, [ctrmsize (cp1.reverseAux seedS) - 1], cp1.reverseAux seedS⟩)
        = some cpc)
    (hbitS : (ctrmask (cp1.reverseAux seedS) [ctrmsize (cp1.reverseAux seedS) - 3]).getD
      (ctrmsize (cp1.reverseAux seedS) - 3) false = true)
    (hbitM : (ctrmask (cp1.reverseAux seedS) [ctrmsize (cp1.reverseAux seedS) - 1]).getD
      (ctrmsize (cp1.reverseAux seedS) - 1) false = true)
    (AS BS AM BM : ℕ) (CS CM : List ℕ)
    (hbandS : ∀ q, q < cprsize (cp1.reverseAux seedS) + cpksize (cp1.reverseAux seedS) →
      ((bandL (cp1.reverseAux seedS) (ctrmsize (cp1.reverseAux seedS) - 3)).getD q false
        = true ↔ q = AS ∨ q = BS))
    (hbandM : ∀ q, q < cprsize (cp1.reverseAux seedS) + cpksize (cp1.reverseAux seedS) →
      ((bandL (cp1.reverseAux seedS) (ctrmsize (cp1.reverseAux seedS) - 1)).getD q false
        = true ↔ q = AM ∨ q = BM))
    (hcommS : ∀ a b, (a = AS ∧ b = BS ∨ a = BS ∧ b = AS) → ∀ c,
      c < cprsize (cp1.reverseAux seedS) + cpksize (cp1.reverseAux seedS) →
      (adjRow (cp1.reverseAux seedS) a).getD c false = true →
      (adjRow (cp1.reverseAux seedS) c).getD b false = true → c ∈ CS)
    (hcommM : ∀ a b, (a = AM ∧ b = BM ∨ a = BM ∧ b = AM) → ∀ c,
      c < cprsize (cp1.reverseAux seedS) + cpksize (cp1.reverseAux seedS) →
      (adjRow (cp1.reverseAux seedS) a).getD c false = true →
      (adjRow (cp1.reverseAux seedS) c).getD b false = true → c ∈ CM)
    (hKS : ∀ c ∈ CS, (c = AM ∨ c = BM) → cprsize (cp1.reverseAux seedS) ≤ c)
    (hKM : ∀ c ∈ CM, (c = AS ∨ c = BS) → cprsize (cp1.reverseAux seedS) ≤ c)
    (hKA : cprsize (cp1.reverseAux seedS) ≤ AM ∧ cprsize (cp1.reverseAux seedS) ≤ BM)
    (hdisj : ∀ c ∈ CM, c ∉ CS)
    (hZ : ∀ p, (p = AM ∨ p = BM) → ∀ c ∈ CM, ∀ z,
      z < cprsize (cp1.reverseAux seedS) + cpksize (cp1.reverseAux seedS) →
      (adjRow (cp1.reverseAux seedS) p).getD z false = true →
      (adjRow (cp1.reverseAux seedS) z).getD c false = true → z ∉ CM)
    (hoS : (cpmap (cp1.reverseAux seedS)).map.CFace ((cpmap (cp1.reverseAux seedS)).map.node (sD cp1))
        (mD cp1) ∨
      (cpmap (cp1.reverseAux seedS)).map.CFace ((cpmap (cp1.reverseAux seedS)).map.node (sD cp1))
        ((cpmap (cp1.reverseAux seedS)).map.edge (mD cp1)))
    (hoM : (cpmap (cp1.reverseAux seedS)).map.CFace ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1))
        (sD cp1) ∨
      (cpmap (cp1.reverseAux seedS)).map.CFace ((cpmap (cp1.reverseAux seedS)).map.node (mD cp1))
        ((cpmap (cp1.reverseAux seedS)).map.edge (sD cp1)))
    (hchk : ∀ et : List Color,
      (cpmap (cp1.reverseAux seed2)).map.CcRingTrace
        (cfcontract ⟨false, [ctrmsize (cp1.reverseAux seed2) - 3], cp1.reverseAux seed2⟩)
        (cpmap (cp1.reverseAux seed2)).cpring et →
      KempeCoclosure ((cpmap (cp1.reverseAux seedS)).map.RingTrace
        (cpmap (cp1.reverseAux seedS)).cpring) et)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cpmap (cp1.reverseAux seedS)).Dart → Dm}
    (hemb : (cpmap (cp1.reverseAux seedS)).map.Embeddable
      (cpmap (cp1.reverseAux seedS)).cpring.reverse)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cpmap (cp1.reverseAux seedS)).map Gm h
      {z | (cpmap (cp1.reverseAux seedS)).map.Kernel
        (cpmap (cp1.reverseAux seedS)).cpring.reverse z}) : False := by
  classical
  set cp := cp1.reverseAux seedS with hcp
  set G := (cpmap cp).map with hG
  set rc := (cpmap cp).cpring.reverse with hrc
  set s := sD cp1 with hs
  set m := mD cp1 with hm
  set N := cprsize cp + cpksize cp with hN
  have hcfg : ConfigProg cp := ConfigProg.of_cfctr hcpcM.choose_spec
  obtain ⟨hoffSL, hspSL, -⟩ := FourColor.contract_ctreeP_lift
    (cf := ⟨false, [ctrmsize cp - 3], cp⟩) hcfg hcpcS.choose_spec
  obtain ⟨hoffML, hspML, -⟩ := FourColor.contract_ctreeP_lift
    (cf := ⟨false, [ctrmsize cp - 1], cp⟩) hcfg hcpcM.choose_spec
  have hplain : G.Plain := cpmap_plain hcfg.cubicProg
  have hee : ∀ x : (cpmap cp).Dart, G.edge (G.edge x) = x := (plain_iff.mp hplain).1
  have hqc := hemb.base.base.base.base.quasicubic
  -- the two flipped E-links in the transversal
  obtain ⟨pre, mid, hpreL⟩ := ctrenum_cfg cp1 h1
  have hlenE : (ctrenum cp).length = ctrmsize cp := length_ctrenum cp
  have hn : ctrmsize cp = pre.length + 3 := by rw [← hlenE, hpreL]; simp
  have hiS : ctrmsize cp - 3 < (ctrenum cp).length := by rw [hlenE]; omega
  have hiM : ctrmsize cp - 1 < (ctrenum cp).length := by rw [hlenE]; omega
  have heS : (ctrenum cp)[ctrmsize cp - 3] = G.edge s := by
    rw [List.getElem_of_eq hpreL hiS]
    simp [hn]; rfl
  have heM : (ctrenum cp)[ctrmsize cp - 1] = G.edge m := by
    rw [List.getElem_of_eq hpreL hiM]
    simp [hn, List.getElem_append_right]; rfl
  -- off the ring and sparse, from the single-index contracts
  have pairOf : ∀ (i : ℕ) (x : (cpmap cp).Dart) (hi : i < (ctrenum cp).length),
      (ctrenum cp)[i] = G.edge x → (ctrmask cp [i]).getD i false = true →
      (∀ y ∈ G.insertE (cfcontract (⟨false, [i], cp⟩ : Config)), y ∉ rc) →
      G.Sparse (G.insertE (cfcontract (⟨false, [i], cp⟩ : Config))) →
      x ∉ rc ∧ G.edge x ∉ rc ∧ G.Sparse (G.insertE [x]) := by
    intro i x hi hx hbit hoff hsp
    have hmem : G.edge x ∈ cfcontract (⟨false, [i], cp⟩ : Config) := by
      rw [← hx]; exact mem_listMask_of_getD _ _ _ hi hbit
    have hm1 : G.edge x ∈ G.insertE (cfcontract (⟨false, [i], cp⟩ : Config)) :=
      mem_insertE_self G hmem
    have hm0 : x ∈ G.insertE (cfcontract (⟨false, [i], cp⟩ : Config)) :=
      (mem_insertE_iff G _ _).mpr ⟨_, hmem, Or.inr (hee x).symm⟩
    refine ⟨hoff x hm0, hoff _ hm1, ?_⟩
    have := sparse_pair_of_mem hsp hm0 hm1 (fun e => (plain_iff.mp hplain).2 x e.symm)
    show G.Sparse [x, G.edge x]
    exact this
  obtain ⟨hs0, hs1, hsps⟩ := pairOf _ s hiS heS hbitS hoffSL hspSL
  obtain ⟨hm0, hm1, hspm⟩ := pairOf _ m hiM heM hbitM hoffML hspML
  -- the ring is one node orbit
  have hnode : ∀ x : (cpmap cp).Dart, x ∉ rc → G.node x ∉ rc := by
    intro x hx hc
    apply hx
    rw [hrc, List.mem_reverse] at hc ⊢
    exact (Hypermap.mem_cpring_node_iff (G := G)).mp hc
  have hsupp : ∀ x : (cpmap cp).Dart, x ∉ rc → G.edge x ∉ rc → ∀ y ∈ G.flipSupp x, y ∉ rc := by
    intro x hx hex y hy
    simp only [flipSupp, fa1, fa2, fed, fb1, fb2, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hx
    · exact hnode _ hx
    · exact hnode _ (hnode _ hx)
    · exact hex
    · exact hnode _ hex
    · exact hnode _ (hnode _ hex)
  -- positions of the two E-links
  have posOf : ∀ (i : ℕ) (x : (cpmap cp).Dart) (hi : i < (ctrenum cp).length) (A B : ℕ),
      (ctrenum cp)[i] = G.edge x →
      (∀ q, q < N → ((bandL cp i).getD q false = true ↔ q = A ∨ q = B)) →
      ∃ a b, (a = A ∧ b = B ∨ a = B ∧ b = A) ∧ IsP cp x a ∧ IsP cp (G.edge x) b := by
    intro i x hi A B hx hband
    rcases isP_ctrenum hcfg hi hband with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [hx, hee] at h2'; rw [hx] at h1'
      exact ⟨B, A, Or.inr ⟨rfl, rfl⟩, h2', h1'⟩
    · rw [hx, hee] at h2'; rw [hx] at h1'
      exact ⟨A, B, Or.inl ⟨rfl, rfl⟩, h2', h1'⟩
  obtain ⟨as, bs, habS, hPas, hPbs⟩ := posOf _ s hiS AS BS heS hbandS
  obtain ⟨am, bm, habM, hPam, hPbm⟩ := posOf _ m hiM AM BM heM hbandM
  have swap : ∀ {A B a b : ℕ}, (a = A ∧ b = B ∨ a = B ∧ b = A) → (b = A ∧ a = B ∨ b = B ∧ a = A) := by
    intro A B a b hab
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  -- apex positions
  have apex : ∀ (x : (cpmap cp).Dart) (a b : ℕ) (L : List ℕ), x ∉ rc → IsP cp x a →
      IsP cp (G.edge x) b →
      (∀ c, c < N → (adjRow cp a).getD c false = true → (adjRow cp c).getD b false = true →
        c ∈ L) →
      ∃ c, IsP cp (G.node x) c ∧ c ∈ L := by
    intro x a b L hx ha hb hL
    obtain ⟨c, hc⟩ := isP_exists hcfg (G.node x)
    obtain ⟨b1, b2⟩ := corner_bits hcfg (hqc.node_node_node hx) ha hb hc
    exact ⟨c, hc, hL c (isP_lt hcfg hc) b1 b2⟩
  have hPas' : IsP cp (G.edge (G.edge s)) as := by rw [hee]; exact hPas
  have hPam' : IsP cp (G.edge (G.edge m)) am := by rw [hee]; exact hPam
  obtain ⟨cs, hPcs, hcsL⟩ := apex s as bs CS hs0 hPas hPbs (hcommS as bs habS)
  obtain ⟨cs', hPcs', hcsL'⟩ := apex (G.edge s) bs as CS hs1 hPbs hPas' (hcommS bs as (swap habS))
  obtain ⟨cm, hPcm, hcmL⟩ := apex m am bm CM hm0 hPam hPbm (hcommM am bm habM)
  obtain ⟨cm', hPcm', hcmL'⟩ := apex (G.edge m) bm am CM hm1 hPbm hPam' (hcommM bm am (swap habM))
  -- orientation: the apex of each quad is an end of the other edge
  have hcsK : cprsize cp ≤ cs := by
    apply hKS cs hcsL
    rcases hoS with hc | hc
    · have := isP_unique hcfg hPcs (hPam.congr hc.symm)
      rcases habM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [this]
    · have := isP_unique hcfg hPcs (hPbm.congr hc.symm)
      rcases habM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [this]
  have hcmK : cprsize cp ≤ cm := by
    apply hKM cm hcmL
    rcases hoM with hc | hc
    · have := isP_unique hcfg hPcm (hPas.congr hc.symm)
      rcases habS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [this]
    · have := isP_unique hcfg hPcm (hPbs.congr hc.symm)
      rcases habS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [this]
  have hamK : cprsize cp ≤ am := by
    rcases habM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hKA.1
    · exact hKA.2
  -- the facts
  have hkns : G.Kernel rc (G.node s) := kernel_of_isP hcfg hPcs hcsK
  have hknm : G.Kernel rc (G.node m) := kernel_of_isP hcfg hPcm hcmK
  have hkA : G.Kernel rc m := kernel_of_isP hcfg hPam hamK
  have hZd : IsP cp (G.edge (G.node m)) am := hPam.congr (cface_edge_node G m).symm
  have hoffZ : G.edge (G.node m) ∉ rc := not_mem_of_isP hcfg hZd hamK
  have neq : ∀ {x y : (cpmap cp).Dart} {p q : ℕ}, IsP cp x p → IsP cp y q → p ≠ q →
      ¬ G.CFace x y := by
    intro x y p q hx hy hpq hxy
    exact hpq (isP_unique hcfg hx (hy.congr hxy.symm))
  have hC1 : ¬ G.CFace (G.node m) (G.node s) :=
    neq hPcm hPcs (fun e => hdisj cm hcmL (e ▸ hcsL))
  have hC2 : ¬ G.CFace (G.node m) (G.node (G.edge s)) :=
    neq hPcm hPcs' (fun e => hdisj cm hcmL (e ▸ hcsL'))
  have hDZ : ¬ G.CFace (G.node (G.edge m)) (G.node (G.edge (G.node m))) := by
    have hPe : IsP cp (G.edge (G.edge (G.node m))) cm := by rw [hee]; exact hPcm
    obtain ⟨z, hPz⟩ := isP_exists hcfg (G.node (G.edge (G.node m)))
    obtain ⟨b1, b2⟩ := corner_bits hcfg (hqc.node_node_node hoffZ) hZd hPe hPz
    have hp : am = AM ∨ am = BM := by
      rcases habM with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hzL := hZ am hp cm hcmL z (isP_lt hcfg hPz) b1 b2
    exact neq hPcm' hPz (fun e => hzL (e ▸ hcmL'))
  exact not_embed_sepMerge' cp1 h1 false hcfg hemb hmin hpre (hsupp s hs0 hs1) (hsupp m hm0 hm1)
    hsps hspm hkns hknm hkA hoffZ hDZ hC1 hC2 hchk

end FourColor

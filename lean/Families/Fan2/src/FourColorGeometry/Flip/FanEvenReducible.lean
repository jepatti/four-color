import FourColorGeometry.Flip.FranklinDarts

/-! # The even n − 2 fan is reducible for every even n (flip, then Franklin's contract)

`not_embed_fanEven W` (hub `n = 2W + 6`): from `not_embed_reducible_flip_cfg`, with
* the coclosure of the full contract `dc :: cc` (`fanFr_coclosure`, Franklin, no Kempe),
* the darts of the flip found from face positions (`FranklinDarts`, `EmbedDarts`),
* hypotheses: Sparse + NoLongLiftB₄ for the three sparse sub-contracts. -/

set_option autoImplicit false

namespace FourColor

open _root_.List Hypermap

section Lists

theorem exists_of_mem_listMask' {α : Type*} : ∀ (m : List Bool) (l : List α) (y : α),
    y ∈ listMask m l → ∃ p, ∃ hp : p < l.length, m.getD p false = true ∧ l[p] = y
  | [], _, y, h => by simp [listMask] at h
  | _ :: _, [], y, h => by simp [listMask] at h
  | true :: m, x :: l, y, h => by
    simp only [listMask, mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, rfl, rfl⟩
    · obtain ⟨p, hp, hb, he⟩ := exists_of_mem_listMask' m l y h
      exact ⟨p + 1, by simp; omega, by simpa using hb, by simpa using he⟩
  | false :: m, x :: l, y, h => by
    simp only [listMask] at h
    obtain ⟨p, hp, hb, he⟩ := exists_of_mem_listMask' m l y h
    exact ⟨p + 1, by simp; omega, by simpa using hb, by simpa using he⟩

variable (W : ℕ)

/-- The darts of a list of kernel-edge indices of the fan. -/
noncomputable def fdl (L : List ℕ) : List (cpmap (fanProg (2 * W + 6))).Dart :=
  listMask (ctrmask (fanProg (2 * W + 6)) L) (ctrenum (fanProg (2 * W + 6)))

/-- The `j`-th kernel edge dart. -/
noncomputable def Ej (j : ℕ) : (cpmap (fanProg (2 * W + 6))).Dart :=
  if h : j < 4 * (2 * W) + 19 then (ctrenum (fanProg (2 * W + 6)))[j]'(by rw [fanW_len]; exact h)
  else (cpmap (fanProg (2 * W + 6))).point

/-- `z` is a dart of the `j`-th kernel edge. -/
def OnE (j : ℕ) (z : (cpmap (fanProg (2 * W + 6))).Dart) : Prop :=
  j < 4 * (2 * W) + 19 ∧ (z = Ej W j ∨ z = (cpmap (fanProg (2 * W + 6))).map.edge (Ej W j))

theorem getD_ctrmask_fan (L : List ℕ) (i : ℕ) :
    (ctrmask (fanProg (2 * W + 6)) L).getD i false = (decide (i < 4 * (2 * W) + 19) && decide (i ∈ L)) := by
  rw [ctrmask, getD_ctrmaskRec, fr_ctrmsize_fanE]; simp

theorem mem_fdl_iff (L : List ℕ) (y : (cpmap (fanProg (2 * W + 6))).Dart) :
    y ∈ (cpmap (fanProg (2 * W + 6))).map.insertE (fdl W L) ↔ ∃ j ∈ L, OnE W j y := by
  rw [mem_insertE_iff]
  constructor
  · rintro ⟨x, hx, hyx⟩
    obtain ⟨p, hp, hb, rfl⟩ := exists_of_mem_listMask' _ _ _ hx
    rw [getD_ctrmask_fan] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    refine ⟨p, hb.2, hb.1, ?_⟩
    simp only [Ej, dif_pos hb.1]; exact hyx
  · rintro ⟨j, hj, hjl, hy⟩
    have hjl' : j < (ctrenum (fanProg (2 * W + 6))).length := by rw [fanW_len]; exact hjl
    refine ⟨_, mem_listMask_of_getD _ _ j hjl' (by rw [getD_ctrmask_fan]; simp [hjl, hj]), ?_⟩
    simp only [Ej, dif_pos hjl] at hy; exact hy

/-- Franklin's contract without `dc`. -/
def ccL : List ℕ :=
  [0, 5, 6, 9] ++ (range (W + 1)).map (fun i => 14 + 6 * i) ++
    (range (W + 1)).map (fun t => 18 + 6 * W + 2 * t)

theorem mem_ccL_iff (x : ℕ) : x ∈ ccL W ↔ x ∈ frCC W ∧ x ≠ 17 + 6 * W := by
  rw [mem_frCC]; simp only [ccL, mem_append, mem_cons, mem_map, mem_range, not_mem_nil, or_false]
  constructor
  · rintro ((h | ⟨i, hi, rfl⟩) | ⟨t, ht, rfl⟩)
    · exact ⟨Or.inl h, by omega⟩
    · exact ⟨Or.inr (Or.inl ⟨i, hi, rfl⟩), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨t, ht, rfl⟩)), by omega⟩
  · rintro ⟨h | ⟨i, hi, rfl⟩ | h | ⟨t, ht, rfl⟩, hne⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨i, hi, rfl⟩)
    · exact absurd h hne
    · exact Or.inr ⟨t, ht, rfl⟩

/-- The three sparse sub-contracts. -/
def aL : List ℕ := (ccL W).filter (fun j => j ≠ 18 + 8 * W)
def bL : List ℕ := (ccL W).filter (fun j => j ≠ 9)
def cL : List ℕ := (ccL W).filter (fun j => j ≠ 9 ∧ j ≠ 18 + 8 * W) ++ [17 + 6 * W]

end Lists

section Main

variable (W : ℕ)

theorem fanW_plain : (cpmap (fanProg (2 * W + 6))).map.Plain := cpmap_plain (fanW_cfg W).cubicProg

theorem isP_Ej {j : ℕ} (hj : j < 4 * (2 * W) + 19) :
    (IsP _ (Ej W j) ((ctrFanE (2 * W)).getD j (0, 0)).1 ∧
      IsP _ ((cpmap (fanProg (2 * W + 6))).map.edge (Ej W j)) ((ctrFanE (2 * W)).getD j (0, 0)).2) ∨
    (IsP _ (Ej W j) ((ctrFanE (2 * W)).getD j (0, 0)).2 ∧
      IsP _ ((cpmap (fanProg (2 * W + 6))).map.edge (Ej W j)) ((ctrFanE (2 * W)).getD j (0, 0)).1) := by
  simp only [Ej, dif_pos hj]; exact fan_isP_E W hj

theorem onE_isP {j : ℕ} {z : (cpmap (fanProg (2 * W + 6))).Dart} (h : OnE W j z) :
    (IsP _ z ((ctrFanE (2 * W)).getD j (0, 0)).1 ∧
      IsP _ ((cpmap (fanProg (2 * W + 6))).map.edge z) ((ctrFanE (2 * W)).getD j (0, 0)).2) ∨
    (IsP _ z ((ctrFanE (2 * W)).getD j (0, 0)).2 ∧
      IsP _ ((cpmap (fanProg (2 * W + 6))).map.edge z) ((ctrFanE (2 * W)).getD j (0, 0)).1) := by
  obtain ⟨hj, rfl | rfl⟩ := h
  · exact isP_Ej W hj
  · rw [(fanW_plain W).edge_edge]
    rcases isP_Ej W hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

theorem getD_9 : (ctrFanE (2 * W)).getD 9 (0, 0) = (kf (2 * W) 2, kf (2 * W) 1) := by
  rw [fr_getD_head _ 9 (by omega)]; rfl

theorem getD_X : (ctrFanE (2 * W)).getD (18 + 8 * W) (0, 0) = (kf (2 * W) 1, kf (2 * W) (2 * W + 4)) := by
  rw [show 18 + 8 * W = 14 + 3 * (2 * W + 1) + (2 * W + 1) by ring, fr_getD_tl _ _ le_rfl]
  simp only [kf]; congr 1; omega

theorem getD_dc : (ctrFanE (2 * W)).getD (17 + 6 * W) (0, 0) = (kf (2 * W) (2 * W + 4), kf (2 * W) 2) := by
  rw [show 17 + 6 * W = 14 + 3 * (2 * W + 1) by ring, fr_getD_dc]

/-- The selected edges other than `dc`, as face pairs. -/
def SpC (x y : ℕ) : Prop :=
  (x = 1 ∧ y = kf (2 * W) 0) ∨ (x = kf (2 * W) 0 ∧ y = kf (2 * W) 1) ∨
  (x = 2 * W + 5 ∧ y = kf (2 * W) 2) ∨ (x = kf (2 * W) 2 ∧ y = kf (2 * W) 1) ∨
  (∃ i ≤ W, x = 3 + 2 * i ∧ y = kf (2 * W) (4 + 2 * i)) ∨
  (∃ t ≤ W, x = kf (2 * W) 1 ∧ y = kf (2 * W) (4 + 2 * t))

theorem spC_of_ccL {j : ℕ} (hj : j ∈ ccL W) :
    SpC W ((ctrFanE (2 * W)).getD j (0, 0)).1 ((ctrFanE (2 * W)).getD j (0, 0)).2 := by
  obtain ⟨hf, hne⟩ := (mem_ccL_iff W j).mp hj
  have := sp_of_frCC hf
  unfold FrSpE at this; unfold SpC
  rcases this with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exfalso
    rw [mem_frCC] at hf
    rcases hf with (rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩ | h' | ⟨t, ht, rfl⟩
    · rw [fr_getD_head _ 0 (by omega)] at h; simp [cheadE, kf] at h
    · rw [fr_getD_head _ 5 (by omega)] at h; simp [cheadE, kf] at h
    · rw [fr_getD_head _ 6 (by omega)] at h; simp [cheadE, kf] at h; try omega
    · rw [fr_getD_head _ 9 (by omega)] at h; simp [cheadE, kf] at h
    · rw [show 14 + 6 * i = 14 + 3 * (2 * i) by ring, fr_getD_blk _ _ (by omega)] at h
      simp [kf] at h; try omega
    · exact hne h'
    · rw [show 18 + 6 * W + 2 * t = 14 + 3 * (2 * W + 1) + (2 * t + 1) by ring,
        fr_getD_tl _ _ (by omega)] at h
      simp [kf] at h; try omega
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

/-- A dart whose face pair is no selected pair is not in the contract. -/
theorem not_mem_cc_of_isP {z : (cpmap (fanProg (2 * W + 6))).Dart} {a b : ℕ}
    (hz : IsP _ z a) (hez : IsP _ ((cpmap (fanProg (2 * W + 6))).map.edge z) b)
    (hn : ¬ SpC W a b ∧ ¬ SpC W b a) :
    z ∉ (cpmap (fanProg (2 * W + 6))).map.insertE (fdl W (ccL W)) := by
  intro hm
  obtain ⟨j, hj, hon⟩ := (mem_fdl_iff W _ z).mp hm
  have hs := spC_of_ccL W hj
  have hcfg := fanW_cfg W
  rcases onE_isP W hon with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [isP_unique hcfg hz h1, isP_unique hcfg hez h2] at hn; exact hn.1 hs
  · rw [isP_unique hcfg hz h1, isP_unique hcfg hez h2] at hn; exact hn.2 hs

variable {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cpmap (fanProg (2 * W + 6))).Dart → Dm}

/-- **Identify a dart by its two faces** (kernel faces). -/
theorem onE_of_isP
    (hemb : (cpmap (fanProg (2 * W + 6))).map.Embeddable (cpmap (fanProg (2 * W + 6))).cpring.reverse)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cpmap (fanProg (2 * W + 6))).map Gm h
      {z | (cpmap (fanProg (2 * W + 6))).map.Kernel (cpmap (fanProg (2 * W + 6))).cpring.reverse z})
    {z : (cpmap (fanProg (2 * W + 6))).Dart} {j a b : ℕ} (hj : j < 4 * (2 * W) + 19)
    (ha : 2 * W + 7 ≤ a) (hb : 2 * W + 7 ≤ b)
    (hz : IsP _ z a) (hez : IsP _ ((cpmap (fanProg (2 * W + 6))).map.edge z) b)
    (hpair : (ctrFanE (2 * W)).getD j (0, 0) = (a, b) ∨ (ctrFanE (2 * W)).getD j (0, 0) = (b, a)) :
    OnE W j z := by
  have hcfg := fanW_cfg W
  have hR : cprsize (fanProg (2 * W + 6)) = 2 * W + 7 := cprsize_fan (2 * W)
  have hplain := fanW_plain W
  have key : ∀ u : (cpmap (fanProg (2 * W + 6))).Dart, IsP _ u a →
      IsP _ ((cpmap (fanProg (2 * W + 6))).map.edge u) b → z = u := by
    intro u hu heu
    exact kernel_double_dart hemb hmin hpre (kernel_of_isP hcfg hz (by omega))
      (not_mem_of_isP hcfg hu (by omega)) (kernel_of_isP hcfg hez (by omega))
      (not_mem_of_isP hcfg heu (by omega)) (cface_of_isP hz hu) (cface_of_isP hez heu)
  refine ⟨hj, ?_⟩
  rcases isP_Ej W hj with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hpair with e | e <;> rw [e] at h1 h2 <;>
    simp only at h1 h2
  · exact Or.inl (key _ h1 h2)
  · refine Or.inr (key _ h2 ?_); rw [hplain.edge_edge]; exact h1
  · refine Or.inr (key _ h2 ?_); rw [hplain.edge_edge]; exact h1
  · exact Or.inl (key _ h1 h2)

end Main

section Finish

theorem pw_pair {D : Type*} {R : D → D → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {l : List D}, l.Pairwise R → ∀ {x y : D}, x ∈ l → y ∈ l → x ≠ y → R x y
  | [], _, _, _, hx, _, _ => by simp at hx
  | a :: l, h, x, y, hx, hy, hne => by
    rw [pairwise_cons] at h
    rcases mem_cons.mp hx with ex | hx' <;> rcases mem_cons.mp hy with ey | hy'
    · exact absurd (ex.trans ey.symm) hne
    · subst ex; exact h.1 _ hy'
    · subst ey; exact hs _ _ (h.1 _ hx')
    · exact pw_pair hs h.2 hx' hy' hne

theorem sparse_single {D : Type*} {G : Hypermap D} (hplain : G.Plain) {l : List D} (hs : G.Sparse l)
    {x : D} (hx : x ∈ l) (hex : G.edge x ∈ l) : G.Sparse (G.insertE [x]) := by
  rw [insertE_cons, insertE_nil]
  unfold Sparse
  refine List.Pairwise.cons ?_ (List.Pairwise.cons (by simp) List.Pairwise.nil)
  intro b hb
  rw [List.mem_singleton] at hb
  subst hb
  exact pw_pair (fun a b h hc => h hc.symm) hs hx hex (Ne.symm (hplain.edge_ne x))

variable (W : ℕ)

theorem onE_edge {j : ℕ} {z : (cpmap (fanProg (2 * W + 6))).Dart} (h : OnE W j z) :
    OnE W j ((cpmap (fanProg (2 * W + 6))).map.edge z) := by
  obtain ⟨hj, rfl | rfl⟩ := h
  · exact ⟨hj, Or.inr rfl⟩
  · exact ⟨hj, Or.inl ((fanW_plain W).edge_edge _)⟩

theorem onE_same {j : ℕ} {y z : (cpmap (fanProg (2 * W + 6))).Dart} (hy : OnE W j y) (hz : OnE W j z) :
    y = z ∨ y = (cpmap (fanProg (2 * W + 6))).map.edge z := by
  have hp := fanW_plain W
  obtain ⟨_, rfl | rfl⟩ := hy <;> obtain ⟨_, e | e⟩ := hz
  · exact Or.inl e.symm
  · right; rw [e, hp.edge_edge]
  · right; rw [e]
  · exact Or.inl e.symm

/-- A ring dart is in the node orbit of the ring. -/
theorem fan_ring_node {x : (cpmap (fanProg (2 * W + 6))).Dart}
    (h : (cpmap (fanProg (2 * W + 6))).map.node x ∈ (cpmap (fanProg (2 * W + 6))).cpring.reverse) :
    x ∈ (cpmap (fanProg (2 * W + 6))).cpring.reverse := by
  rw [List.mem_reverse] at h ⊢
  exact (Hypermap.mem_cpring_node_iff (G := (cpmap (fanProg (2 * W + 6))).map)).mp h

theorem fan_offring {L : List ℕ} (hL : ∀ j ∈ L, j ∈ frCC W) :
    ∀ y ∈ (cpmap (fanProg (2 * W + 6))).map.insertE (fdl W L),
      y ∉ (cpmap (fanProg (2 * W + 6))).cpring.reverse := by
  intro y hy
  obtain ⟨j, hj, hon⟩ := (mem_fdl_iff W L y).mp hy
  have hm : y ∈ (cpmap (fanProg (2 * W + 6))).map.insertE (fdl W (frCC W)) :=
    (mem_fdl_iff W _ y).mpr ⟨j, hL j hj, hon⟩
  exact notMem_cfring_of_mem_insertE_cfcontract (cf := cfFanFr W) (fanW_cfg W) hm

/-- Third face of a corner is adjacent to both faces of the edge. -/
theorem fan_corner
    (hemb : (cpmap (fanProg (2 * W + 6))).map.Embeddable (cpmap (fanProg (2 * W + 6))).cpring.reverse)
    {z : (cpmap (fanProg (2 * W + 6))).Dart} (hz : z ∉ (cpmap (fanProg (2 * W + 6))).cpring.reverse)
    {A B T : ℕ} (hA : IsP _ z A) (hB : IsP _ ((cpmap (fanProg (2 * W + 6))).map.edge z) B)
    (hT : IsP _ ((cpmap (fanProg (2 * W + 6))).map.node z) T) :
    Adj (2 * W) T A ∧ Adj (2 * W) T B := by
  set G := (cpmap (fanProg (2 * W + 6))).map
  have hq : G.node (G.node (G.node z)) = z := hemb.base.base.base.base.quasicubic.node_node_node hz
  refine ⟨fan_adj_isP W hT hA (adj_node z), ?_⟩
  have hw : IsP _ (G.node (G.node z)) B := hB.congr (cface_edge_nn hq)
  have hq' : G.node (G.node (G.node (G.node (G.node z)))) = G.node (G.node z) := by rw [hq]
  have hew : IsP _ (G.edge (G.node (G.node z))) T := by
    have := cface_edge_nn (G := G) hq'
    rw [hq] at this
    exact hT.congr this.symm
  exact adj_symm (fan_adj_isP W hw hew (adj_edge _))

variable {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cpmap (fanProg (2 * W + 6))).Dart → Dm}

theorem fan_finish [DecidableEq Dm]
    (hemb : (cpmap (fanProg (2 * W + 6))).map.Embeddable (cpmap (fanProg (2 * W + 6))).cpring.reverse)
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cpmap (fanProg (2 * W + 6))).map Gm h
      {z | (cpmap (fanProg (2 * W + 6))).map.Kernel (cpmap (fanProg (2 * W + 6))).cpring.reverse z})
    {LA LB LC : List ℕ} {j1 j2 : ℕ}
    (hj : (j1 = 18 + 8 * W ∧ j2 = 9) ∨ (j1 = 9 ∧ j2 = 18 + 8 * W))
    (hLA : ∀ j, j ∈ LA ↔ j ∈ ccL W ∧ j ≠ j2) (hLB : ∀ j, j ∈ LB ↔ j ∈ ccL W ∧ j ≠ j1)
    (hLC : ∀ j, j ∈ LC ↔ (j ∈ ccL W ∧ j ≠ 9 ∧ j ≠ 18 + 8 * W) ∨ j = 17 + 6 * W)
    (hspA : (cpmap (fanProg (2 * W + 6))).map.Sparse ((cpmap (fanProg (2 * W + 6))).map.insertE (fdl W LA)))
    (hnlA : (cpmap (fanProg (2 * W + 6))).map.NoLongLiftB₄ (cpmap (fanProg (2 * W + 6))).cpring.reverse (fdl W LA))
    (hspB : (cpmap (fanProg (2 * W + 6))).map.Sparse ((cpmap (fanProg (2 * W + 6))).map.insertE (fdl W LB)))
    (hnlB : (cpmap (fanProg (2 * W + 6))).map.NoLongLiftB₄ (cpmap (fanProg (2 * W + 6))).cpring.reverse (fdl W LB))
    (hspC : (cpmap (fanProg (2 * W + 6))).map.Sparse ((cpmap (fanProg (2 * W + 6))).map.insertE (fdl W LC)))
    (hnlC : (cpmap (fanProg (2 * W + 6))).map.NoLongLiftB₄ (cpmap (fanProg (2 * W + 6))).cpring.reverse (fdl W LC))
    {dc : (cpmap (fanProg (2 * W + 6))).Dart}
    (hd : OnE W (17 + 6 * W) dc)
    (h1 : OnE W j1 ((cpmap (fanProg (2 * W + 6))).map.node dc))
    (h2 : OnE W j2 ((cpmap (fanProg (2 * W + 6))).map.node ((cpmap (fanProg (2 * W + 6))).map.node dc)))
    (hpos : IsP _ ((cpmap (fanProg (2 * W + 6))).map.node dc) (kf (2 * W) 1)) : False := by
  set G := (cpmap (fanProg (2 * W + 6))).map with hG
  set rc := (cpmap (fanProg (2 * W + 6))).cpring.reverse with hrc
  have hcfg := fanW_cfg W
  have hR : cprsize (fanProg (2 * W + 6)) = 2 * W + 7 := cprsize_fan (2 * W)
  have hplain := fanW_plain W
  have hqc := hemb.base.base.base.base.quasicubic
  have hj1 : j1 ∈ ccL W := by
    rw [mem_ccL_iff, mem_frCC]; rcases hj with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨W, by omega, by ring⟩)), by omega⟩
    · exact ⟨Or.inl (by omega), by omega⟩
  have hj2 : j2 ∈ ccL W := by
    rw [mem_ccL_iff, mem_frCC]; rcases hj with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨Or.inl (by omega), by omega⟩
    · exact ⟨Or.inr (Or.inr (Or.inr ⟨W, by omega, by ring⟩)), by omega⟩
  have hj12 : j1 ≠ j2 := by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hccfr : ∀ j ∈ ccL W, j ∈ frCC W := fun j hj => ((mem_ccL_iff W j).mp hj).1
  have hidc : 17 + 6 * W ∈ frCC W := (mem_frCC W _).mpr (Or.inr (Or.inr (Or.inl rfl)))
  -- the faces of dc
  obtain ⟨P, Q, hP, hQ, hPQ⟩ : ∃ P Q, IsP _ dc P ∧ IsP _ (G.edge dc) Q ∧
      ((P = kf (2 * W) (2 * W + 4) ∧ Q = kf (2 * W) 2) ∨ (P = kf (2 * W) 2 ∧ Q = kf (2 * W) (2 * W + 4))) := by
    rcases onE_isP W hd with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [getD_dc] at a b
    · exact ⟨_, _, a, b, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, a, b, Or.inr ⟨rfl, rfl⟩⟩
  have hPR : 2 * W + 7 ≤ P := by rcases hPQ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [kf] <;> omega
  have hQR : 2 * W + 7 ≤ Q := by rcases hPQ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [kf] <;> omega
  have hd0 : dc ∉ rc := not_mem_of_isP hcfg hP (by omega)
  have hd1 : G.edge dc ∉ rc := not_mem_of_isP hcfg hQ (by omega)
  -- membership of the contract
  have memfr : ∀ x, x ∈ G.insertE (dc :: fdl W (ccL W)) ↔ x ∈ G.insertE (fdl W (frCC W)) := by
    intro x
    rw [insertE_cons, mem_cons, mem_cons, mem_fdl_iff, mem_fdl_iff]
    constructor
    · rintro (rfl | rfl | ⟨j, hj, hon⟩)
      · exact ⟨_, hidc, hd⟩
      · exact ⟨_, hidc, onE_edge W hd⟩
      · exact ⟨j, hccfr j hj, hon⟩
    · rintro ⟨j, hj, hon⟩
      by_cases e : j = 17 + 6 * W
      · subst e
        rcases onE_same W hon hd with e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨j, (mem_ccL_iff W j).mpr ⟨hj, e⟩, hon⟩)
  have hoff : ∀ x ∈ G.insertE (dc :: fdl W (ccL W)), x ∉ rc := fun x hx =>
    notMem_cfring_of_mem_insertE_cfcontract (cf := cfFanFr W) hcfg ((memfr x).mp hx)
  have hn1 : G.node dc ∈ G.insertE (fdl W (ccL W)) := (mem_fdl_iff W _ _).mpr ⟨j1, hj1, h1⟩
  have hn2 : G.node (G.node dc) ∈ G.insertE (fdl W (ccL W)) := (mem_fdl_iff W _ _).mpr ⟨j2, hj2, h2⟩
  have hdc : dc ∉ G.insertE (fdl W (ccL W)) := by
    apply not_mem_cc_of_isP W hP hQ
    unfold SpC; simp only [kf]
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [kf] <;> omega
  have hne1 : 1 ≤ (fdl W (ccL W)).length := by
    rcases hl : fdl W (ccL W) with _ | ⟨a, l⟩
    · rw [hl] at hn1; simp at hn1
    · simp
  have hLAfr : ∀ j ∈ LA, j ∈ frCC W := fun j hj => hccfr j ((hLA j).mp hj).1
  have hLBfr : ∀ j ∈ LB, j ∈ frCC W := fun j hj => hccfr j ((hLB j).mp hj).1
  have hLCfr : ∀ j ∈ LC, j ∈ frCC W := fun j hj => by
    rcases (hLC j).mp hj with ⟨h, -⟩ | rfl
    · exact hccfr j h
    · exact hidc
  have hidcC : 17 + 6 * W ∈ LC := (hLC _).mpr (Or.inr rfl)
  have hsp1 : G.Sparse (G.insertE [dc]) :=
    sparse_single hplain hspC ((mem_fdl_iff W _ _).mpr ⟨_, hidcC, hd⟩)
      ((mem_fdl_iff W _ _).mpr ⟨_, hidcC, onE_edge W hd⟩)
  have hj1A : j1 ∈ LA := (hLA j1).mpr ⟨hj1, hj12⟩
  have hsp2 : G.Sparse (G.insertE [G.node dc]) :=
    sparse_single hplain hspA ((mem_fdl_iff W _ _).mpr ⟨_, hj1A, h1⟩)
      ((mem_fdl_iff W _ _).mpr ⟨_, hj1A, onE_edge W h1⟩)
  have hkn : G.Kernel rc (G.node dc) := kernel_of_isP hcfg hpos (by simp [kf]; omega)
  have hnr : G.node (G.edge dc) ∉ rc := fun hm => hd1 (fan_ring_node W hm)
  have hcf : ¬ G.CFace (G.node dc) (G.node (G.edge dc)) := fun hc =>
    kernel_no_digon_end hemb hmin hpre hd0 hd1 hkn hnr hc
  have hb2r : G.node (G.node (G.edge dc)) ∉ rc := fun hm => hnr (fan_ring_node W hm)
  have hb2c : G.node (G.node (G.edge dc)) ∉ G.insertE (fdl W (ccL W)) := by
    obtain ⟨T, hT⟩ := isP_exists hcfg (G.node (G.edge dc))
    have hQ' : IsP _ (G.edge (G.edge dc)) P := by rw [hplain.edge_edge]; exact hP
    obtain ⟨a1, a2⟩ := fan_corner W hemb hd1 hQ hQ' hT
    have hT4 : T = 2 * W + 4 := by
      have := (by
        rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact fep_nbr3 a2 a1
        · exact fep_nbr3 a1 a2 : T = kf (2 * W) 1 ∨ T = 2 * W + 4)
      rcases this with e | e
      · exact absurd (cface_of_isP hpos (e ▸ hT)) hcf
      · exact e
    have hq : G.node (G.node (G.node (G.edge dc))) = G.edge dc := hqc.node_node_node hd1
    have hz : IsP _ (G.node (G.node (G.edge dc))) P := hQ'.congr (cface_edge_nn hq)
    have hq' : G.node (G.node (G.node (G.node (G.node (G.edge dc))))) = G.node (G.node (G.edge dc)) := by
      rw [hq]
    have hez : IsP _ (G.edge (G.node (G.node (G.edge dc)))) T := by
      have := cface_edge_nn (G := G) hq'
      rw [hq] at this
      exact hT.congr this.symm
    apply not_mem_cc_of_isP W hz hez
    rw [hT4]; unfold SpC; simp only [kf]
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [kf] <;> omega
  have hA : ∀ y ∈ G.insertE (fdl W (ccL W)), y ≠ G.node (G.node dc) →
      y ≠ G.edge (G.node (G.node dc)) → y ∈ G.insertE (fdl W LA) := by
    intro y hy n1 n2
    obtain ⟨j, hj, hon⟩ := (mem_fdl_iff W _ y).mp hy
    by_cases e : j = j2
    · subst e; rcases onE_same W hon h2 with e | e
      · exact absurd e n1
      · exact absurd e n2
    · exact (mem_fdl_iff W _ y).mpr ⟨j, (hLA j).mpr ⟨hj, e⟩, hon⟩
  have hB : ∀ y ∈ G.insertE (fdl W (ccL W)), y ≠ G.node dc → y ≠ G.edge (G.node dc) →
      y ∈ G.insertE (fdl W LB) := by
    intro y hy n1 n2
    obtain ⟨j, hj, hon⟩ := (mem_fdl_iff W _ y).mp hy
    by_cases e : j = j1
    · subst e; rcases onE_same W hon h1 with e | e
      · exact absurd e n1
      · exact absurd e n2
    · exact (mem_fdl_iff W _ y).mpr ⟨j, (hLB j).mpr ⟨hj, e⟩, hon⟩
  have hC : ∀ y ∈ G.insertE (fdl W (ccL W)), y ≠ G.node dc → y ≠ G.edge (G.node dc) →
      y ≠ G.node (G.node dc) → y ≠ G.edge (G.node (G.node dc)) → y ∈ G.insertE (fdl W LC) := by
    intro y hy n1 n2 n3 n4
    obtain ⟨j, hjc, hon⟩ := (mem_fdl_iff W _ y).mp hy
    by_cases e1 : j = j1
    · subst e1; rcases onE_same W hon h1 with e | e
      · exact absurd e n1
      · exact absurd e n2
    by_cases e2 : j = j2
    · subst e2; rcases onE_same W hon h2 with e | e
      · exact absurd e n3
      · exact absurd e n4
    refine (mem_fdl_iff W _ y).mpr ⟨j, (hLC j).mpr (Or.inl ⟨hjc, ?_, ?_⟩), hon⟩ <;>
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hCd : dc ∈ G.insertE (fdl W LC) := (mem_fdl_iff W _ _).mpr ⟨_, hidcC, hd⟩
  have hcocl : ∀ et : List Color, G.CcRingTrace (dc :: fdl W (ccL W)) rc.reverse et →
      KempeCoclosure (G.RingTrace rc.reverse) et := by
    intro et ⟨k, hk, het⟩
    exact fanFr_coclosure W et ⟨k, ⟨fun x => (hk.edge x).trans (memfr x), hk.face⟩, het⟩
  exact not_embed_reducible_flip_cfg hemb hmin hpre hoff hdc hne1 hsp1 hsp2 hkn hnr hcf hn1 hn2
    hb2r hb2c (fan_offring W hLAfr) hspA hnlA (fan_offring W hLBfr) hspB hnlB
    (fan_offring W hLCfr) hspC hnlC hA hB hC hCd hcocl

end Finish

section Final

variable (W : ℕ)

theorem mem_aL (j : ℕ) : j ∈ aL W ↔ j ∈ ccL W ∧ j ≠ 18 + 8 * W := by simp [aL]
theorem mem_bL (j : ℕ) : j ∈ bL W ↔ j ∈ ccL W ∧ j ≠ 9 := by simp [bL]
theorem mem_cL (j : ℕ) : j ∈ cL W ↔ (j ∈ ccL W ∧ j ≠ 9 ∧ j ≠ 18 + 8 * W) ∨ j = 17 + 6 * W := by
  simp [cL]

/-- **The even n − 2 fan (hub `2W + 6`, `2W + 4` consecutive fives) does not embed in a minimal
counter-example**, given Sparse + NoLongLiftB₄ for the three sparse sub-contracts. -/
theorem not_embed_fanEven_of
    (hspA : (cpmap (fanProg (2 * W + 6))).map.Sparse ((cpmap (fanProg (2 * W + 6))).map.insertE (fdl W (aL W))))
    (hnlA : (cpmap (fanProg (2 * W + 6))).map.NoLongLiftB₄ (cpmap (fanProg (2 * W + 6))).cpring.reverse (fdl W (aL W)))
    (hspB : (cpmap (fanProg (2 * W + 6))).map.Sparse ((cpmap (fanProg (2 * W + 6))).map.insertE (fdl W (bL W))))
    (hnlB : (cpmap (fanProg (2 * W + 6))).map.NoLongLiftB₄ (cpmap (fanProg (2 * W + 6))).cpring.reverse (fdl W (bL W)))
    (hspC : (cpmap (fanProg (2 * W + 6))).map.Sparse ((cpmap (fanProg (2 * W + 6))).map.insertE (fdl W (cL W))))
    (hnlC : (cpmap (fanProg (2 * W + 6))).map.NoLongLiftB₄ (cpmap (fanProg (2 * W + 6))).cpring.reverse (fdl W (cL W)))
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfFanFr W)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfFanFr W)).map Gm h
      {z | (cfmap (cfFanFr W)).map.Kernel (cfring (cfFanFr W)) z}) : False := by
  classical
  set G := (cpmap (fanProg (2 * W + 6))).map with hG
  have hemb : G.Embeddable (cpmap (fanProg (2 * W + 6))).cpring.reverse :=
    embeddable_fan (cf := cfFanFr W) (n := 2 * W + 6) (by omega) rfl
  have hcfg := fanW_cfg W
  have hplain := fanW_plain W
  have hqc := hemb.base.base.base.base.quasicubic
  have hpre' : Preembedding G Gm h {z | G.Kernel (cpmap (fanProg (2 * W + 6))).cpring.reverse z} := hpre
  have hR : cprsize (fanProg (2 * W + 6)) = 2 * W + 7 := cprsize_fan (2 * W)
  have kk : ∀ c, cprsize (fanProg (2 * W + 6)) ≤ kf (2 * W) c := fun c => by rw [hR]; simp [kf]
  -- the hub edge h-v(m+3)
  have hxo : OnE W (18 + 8 * W) (Ej W (18 + 8 * W)) := ⟨by omega, Or.inl rfl⟩
  set x := Ej W (18 + 8 * W)
  obtain ⟨A, B, hA, hB, hAB⟩ : ∃ A B, IsP _ x A ∧ IsP _ (G.edge x) B ∧
      ((A = kf (2 * W) 1 ∧ B = kf (2 * W) (2 * W + 4)) ∨ (A = kf (2 * W) (2 * W + 4) ∧ B = kf (2 * W) 1)) := by
    rcases onE_isP W hxo with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [getD_X] at a b
    · exact ⟨_, _, a, b, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, a, b, Or.inr ⟨rfl, rfl⟩⟩
  have hx0 : x ∉ (cpmap (fanProg (2 * W + 6))).cpring.reverse :=
    not_mem_of_isP hcfg hA (by rcases hAB with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact kk _)
  have hx1 : G.edge x ∉ (cpmap (fanProg (2 * W + 6))).cpring.reverse :=
    not_mem_of_isP hcfg hB (by rcases hAB with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> exact kk _)
  have third : ∀ {T : ℕ}, Adj (2 * W) T A → Adj (2 * W) T B →
      T = kf (2 * W) (2 * W + 3) ∨ T = kf (2 * W) 2 := by
    intro T a1 a2
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fep_nbr2 a1 a2
    · exact fep_nbr2 a2 a1
  obtain ⟨T1, hT1⟩ := isP_exists hcfg (G.node x)
  obtain ⟨T2, hT2⟩ := isP_exists hcfg (G.node (G.edge x))
  have c1 := fan_corner W hemb hx0 hA hB hT1
  have hBx : IsP _ (G.edge (G.edge x)) A := by rw [hplain.edge_edge]; exact hA
  have c2 := fan_corner W hemb hx1 hB hBx hT2
  have t1 := third c1.1 c1.2
  have t2 := third c2.2 c2.1
  have hT1k : cprsize (fanProg (2 * W + 6)) ≤ T1 := by rcases t1 with rfl | rfl <;> exact kk _
  have hT2k : cprsize (fanProg (2 * W + 6)) ≤ T2 := by rcases t2 with rfl | rfl <;> exact kk _
  have hne : T1 ≠ T2 := by
    rintro rfl
    exact kernel_no_digon_end hemb hmin hpre' hx0 hx1 (kernel_of_isP hcfg hT1 hT1k)
      (not_mem_of_isP hcfg hT2 hT2k) (cface_of_isP hT1 hT2)
  -- the corner (h, v(m+3), v(m+4)) at one end
  obtain ⟨y, hyo, hy0, hny, hy⟩ : ∃ y, OnE W (18 + 8 * W) y ∧
      y ∉ (cpmap (fanProg (2 * W + 6))).cpring.reverse ∧ IsP _ (G.node y) (kf (2 * W) 2) ∧
      ((IsP _ y (kf (2 * W) 1) ∧ IsP _ (G.edge y) (kf (2 * W) (2 * W + 4))) ∨
        (IsP _ y (kf (2 * W) (2 * W + 4)) ∧ IsP _ (G.edge y) (kf (2 * W) 1))) := by
    rcases t1 with e1 | e1
    · rcases t2 with e2 | e2
      · exact absurd (e1.trans e2.symm) hne
      · refine ⟨G.edge x, onE_edge W hxo, hx1, e2 ▸ hT2, ?_⟩
        rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨hB, hBx⟩
        · exact Or.inl ⟨hB, hBx⟩
    · refine ⟨x, hxo, hx0, e1 ▸ hT1, ?_⟩
      rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hA, hB⟩
      · exact Or.inr ⟨hA, hB⟩
  have hq : G.node (G.node (G.node y)) = y := hqc.node_node_node hy0
  have hk2 : 2 * W + 7 ≤ kf (2 * W) 2 := by simp [kf]
  have hk1 : 2 * W + 7 ≤ kf (2 * W) 1 := by simp [kf]
  have hkX : 2 * W + 7 ≤ kf (2 * W) (2 * W + 4) := by simp [kf]
  rcases hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
  · -- dc = node (node y)
    have hdP : IsP _ (G.node (G.node y)) (kf (2 * W) (2 * W + 4)) := hy2.congr (cface_edge_nn hq)
    have hq' : G.node (G.node (G.node (G.node (G.node y)))) = G.node (G.node y) := by rw [hq]
    have hdQ : IsP _ (G.edge (G.node (G.node y))) (kf (2 * W) 2) := by
      have := cface_edge_nn (G := G) hq'
      rw [hq] at this
      exact hny.congr this.symm
    have hd := onE_of_isP W hemb hmin hpre' (by omega) hkX hk2 hdP hdQ (Or.inl (getD_dc W))
    have hn1 : G.node (G.node (G.node y)) = y := hq
    have h2 := onE_of_isP W hemb hmin hpre' (j := 9) (by omega) hk2 hk1 hny
      (hy1.congr (cface_edge_node' (G := G) y).symm) (Or.inl (getD_9 W))
    exact fan_finish W hemb hmin hpre' (j1 := 18 + 8 * W) (j2 := 9) (Or.inl ⟨rfl, rfl⟩)
      (mem_bL W) (mem_aL W) (mem_cL W) hspB hnlB hspA hnlA hspC hnlC hd
      (by rw [hn1]; exact hyo) (by rw [hn1]; exact h2) (by rw [hn1]; exact hy1)
  · -- dc = node y
    have hdQ : IsP _ (G.edge (G.node y)) (kf (2 * W) (2 * W + 4)) :=
      hy1.congr (cface_edge_node' (G := G) y).symm
    have hd := onE_of_isP W hemb hmin hpre' (by omega) hk2 hkX hny hdQ (Or.inr (getD_dc W))
    have hn1P : IsP _ (G.node (G.node y)) (kf (2 * W) 1) := hy2.congr (cface_edge_nn hq)
    have hq' : G.node (G.node (G.node (G.node (G.node y)))) = G.node (G.node y) := by rw [hq]
    have hn1Q : IsP _ (G.edge (G.node (G.node y))) (kf (2 * W) 2) := by
      have := cface_edge_nn (G := G) hq'
      rw [hq] at this
      exact hny.congr this.symm
    have h1 := onE_of_isP W hemb hmin hpre' (j := 9) (by omega) hk1 hk2 hn1P hn1Q (Or.inr (getD_9 W))
    exact fan_finish W hemb hmin hpre' (j1 := 9) (j2 := 18 + 8 * W) (Or.inr ⟨rfl, rfl⟩)
      (mem_aL W) (mem_bL W) (mem_cL W) hspA hnlA hspB hnlB hspC hnlC hd h1
      (by rw [hq]; exact hyo) hn1P

end Final

end FourColor

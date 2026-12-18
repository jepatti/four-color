import Lean632.LiftCheckB5

/-!
# Sparseness of a contract from its lifted darts

`sparse_of_check`: the contract of a configuration is sparse (no two contracted darts at one
node) as soon as no two lifted darts `(a, b)`, `(b, c)` have `a` adjacent to `c` in the
adjacency rows.  Avoids evaluating the port's `cfctr` compiler symbolically.
-/

namespace FourColor

open Hypermap

theorem pow3_cases {α : Type*} (f : Equiv.Perm α) (u : α) (h : f (f (f u)) = u) :
    ∀ n : ℕ, (f ^ n) u = u ∨ (f ^ n) u = f u ∨ (f ^ n) u = f (f u) := by
  intro n
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases ih with e | e | e <;> rw [e]
    · right; left; rfl
    · right; right; rfl
    · left; exact h

theorem insertE_sublist {D : Type*} (G : Hypermap D) : ∀ {p q : List D}, p.Sublist q →
    (G.insertE p).Sublist (G.insertE q) := by
  intro p q h
  induction h with
  | slnil => exact List.Sublist.slnil
  | cons a _ ih => exact (ih.cons _).cons _
  | cons_cons a _ ih => exact (ih.cons_cons _).cons_cons _

theorem listMask_sublist' {α : Type*} : ∀ (m : List Bool) (l : List α),
    (listMask m l).Sublist l := by
  intro m
  induction m with
  | nil => intro l; rw [listMask_nil_mask]; exact List.nil_sublist l
  | cons b m ih =>
    intro l
    cases l with
    | nil => rw [listMask_nil_list]
    | cons x l =>
      cases b
      · exact (ih l).cons x
      · exact (ih l).cons_cons x

theorem sparse_of_check {cf : Config} (hcfg : ConfigProg cf.prog)
    {rows : List (List Bool)} (hrows : rows = adjRows cf.prog)
    (H : ∀ d₁ ∈ liftDarts cf, ∀ d₂ ∈ liftDarts cf, d₁.2.2 = d₂.2.1 →
      (rows.getD d₁.2.1 []).getD d₂.2.2 false = false) :
    (cfmap cf).map.Sparse ((cfmap cf).map.insertE (cfcontract cf)) := by
  classical
  change (cpmap cf.prog).map.Sparse ((cpmap cf.prog).map.insertE
    (listMask (cfcontractMask cf) (ctrenum cf.prog)))
  set cp := cf.prog with hcp
  set G := (cpmap cp).map with hG
  set L := (cpmap cp).cpring ++ cpker cp with hL
  set E := ctrenum cp with hE
  set R := cprsize cp with hR
  set N := cprsize cp + cpksize cp with hN
  have hplain : G.Plain := cpmap_plain hcfg.cubicProg
  have hbridge : G.Bridgeless := cpmap_bridgeless hcfg.cubicProg
  have hsimple : G.Simple L := cpmap_simple hcfg
  have hringlen : (cpmap cp).cpring.length = R := size_ring_cpmap cp
  have hLlen : L.length = N := by
    rw [hL, List.length_append, size_ring_cpmap, size_cpker hcfg]
  have hElen : E.length = ctrmsize cp := length_ctrenum cp
  -- face positions
  have hex : ∀ u, ∃ p, ∃ hp : p < L.length, G.CFace u L[p] := by
    intro u
    obtain ⟨y, hy, huy⟩ := cpmap_cover hcfg u
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hy
    exact ⟨p, hp, huy⟩
  have hpw := List.pairwise_iff_getElem.mp hsimple
  have huniq : ∀ u p p' (hp : p < L.length) (hp' : p' < L.length),
      G.CFace u L[p] → G.CFace u L[p'] → p = p' := by
    intro u p p' hp hp' h1 h2
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hpw p p' hp hp' hlt (h1.symm.trans h2)
    · exact hpw p' p hp' hp hlt (h2.symm.trans h1)
  choose pos hpos hposf using hex
  have hpos_eq : ∀ u p (hp : p < L.length), G.CFace u L[p] → pos u = p :=
    fun u p hp h => huniq u _ p (hpos u) hp (hposf u) h
  have hpos_ne : ∀ a b, ¬ G.CFace a b → pos a ≠ pos b := by
    intro a b hab he
    apply hab
    have h2 := hposf b
    have h1 := hposf a
    simp only [he] at h1
    exact h1.trans h2.symm
  have hrowbit0 : ∀ a b, G.Adj a b → (rows.getD (pos b) []).getD (pos a) false = true := by
    intro a b hab
    rw [hrows, adjRows, getD_range_map (by have := hpos b; omega)]
    refine adjRow_of_adj hcfg (by have := hpos b; omega) (by have := hpos a; omega) ?_
    exact (adj_congr_left (hposf a) _).mp ((adj_congr_right (hposf b) _).mp hab)
  have hband : ∀ i (hi : i < E.length), ∀ y, (y = E[i] ∨ y = G.edge E[i]) →
      ((ctrband cp (singleMask (ctrmsize cp) i)).ring
        ++ (ctrband cp (singleMask (ctrmsize cp) i)).kernel).getD (pos y) false = true := by
    intro i hi y hy
    have hsl : (singleMask (ctrmsize cp) i).length = ctrmsize cp := length_singleMask _ _
    have hprop := properCfMask_ctrband hcfg hsl
    have hfb : G.Fband (G.insertE (listMask (singleMask (ctrmsize cp) i) E)) y := by
      rw [listMask_singleMask (ctrmsize cp) i E hi hElen.symm]
      refine ⟨y, ?_, Equiv.Perm.SameCycle.refl _ _⟩
      rcases hy with rfl | rfl <;> simp
    obtain ⟨z, hz, hyz⟩ := (ctrband_correct hcfg hsl y).mp hfb
    have hcm : cpmask (ctrband cp (singleMask (ctrmsize cp) i)) cp
        = listMask ((ctrband cp (singleMask (ctrmsize cp) i)).ring
            ++ (ctrband cp (singleMask (ctrmsize cp) i)).kernel) L := by
      rw [hL, listMask_append _ _ (by rw [hprop.1, size_ring_cpmap])]
      rfl
    rw [hcm] at hz
    obtain ⟨p, hp, hbit, rfl⟩ := exists_of_mem_listMask _ _ hz
    rwa [hpos_eq y p hp hyz]
  -- every contracted dart gives a lifted dart
  have hdart : ∀ y ∈ G.insertE (listMask (cfcontractMask cf) E), ∃ i, ∃ hi : i < E.length,
      (y = E[i] ∨ y = G.edge E[i]) ∧ (i, pos y, pos (G.edge y)) ∈ liftDarts cf := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := (mem_insertE_iff G _ y).mp hy
    obtain ⟨i, hi, hci, rfl⟩ := exists_of_mem_listMask _ _ hx
    refine ⟨i, hi, hyx, mem_liftDarts (by rw [← hElen]; exact hi) hci (hband i hi y hyx)
      (hband i hi (G.edge y) ?_) ?_⟩
    · rcases hyx with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (hplain.edge_edge _)
    · exact hpos_ne y (G.edge y) (hbridge y)
  have hcub : G.Quasicubic (cpmap cp).cpring := cpmap_cubic hcfg.cubicProg
  have hnd : (G.insertE (listMask (cfcontractMask cf) E)).Nodup := by
    have h1 := uniq_ctrenum hcfg
    rw [insertE_append] at h1
    exact ((List.nodup_append.mp h1).2.1).sublist (insertE_sublist G (listMask_sublist' _ _))
  have hoff : ∀ y ∈ G.insertE (listMask (cfcontractMask cf) E), y ∉ (cpmap cp).cpring := by
    intro y hy hr
    exact notMem_cfring_of_mem_insertE_cfcontract hcfg (x := y) hy (List.mem_reverse.mpr hr)
  -- two contracted darts never satisfy `v = node u`
  have key : ∀ u ∈ G.insertE (listMask (cfcontractMask cf) E),
      ∀ v ∈ G.insertE (listMask (cfcontractMask cf) E), v = G.node u → False := by
    intro u hu v hv hvu
    obtain ⟨i, hi, -, hdu⟩ := hdart u hu
    obtain ⟨i', hi', -, hdv⟩ := hdart v hv
    have h3 : G.node (G.node (G.node u)) = u := hcub.node_node_node (hoff u hu)
    have hfv : G.face (G.edge v) = u := G.node.injective ((G.edgeK v).trans hvu)
    have hfu : G.face (G.edge u) = G.node v :=
      G.node.injective ((G.edgeK u).trans (by rw [hvu, h3]))
    have hfw : G.face (G.edge (G.node v)) = v := G.node.injective (G.edgeK _)
    have c1 : G.CFace (G.edge v) u := by
      have h := G.cface_face (G.edge v); rwa [hfv] at h
    have c2 : G.CFace (G.edge u) (G.node v) := by
      have h := G.cface_face (G.edge u); rwa [hfu] at h
    have c3 : G.CFace (G.edge (G.node v)) v := by
      have h := G.cface_face (G.edge (G.node v)); rwa [hfw] at h
    have hA : G.Adj (G.edge u) v :=
      (adj_congr_left c2.symm _).mp ((adj_congr_right c3 _).mp (adj_edge _))
    have hb := hrowbit0 _ _ hA
    have hp : pos (G.edge v) = pos u := hpos_eq _ _ (hpos u) (c1.trans (hposf u))
    have := H _ hdv _ hdu hp
    simp only at this
    rw [hb] at this
    exact Bool.noConfusion this
  refine List.Nodup.pairwise_of_forall_ne hnd ?_
  intro u hu v hv hne hc
  have h3 : G.node (G.node (G.node u)) = u := hcub.node_node_node (hoff u hu)
  obtain ⟨k, hk⟩ := hc.exists_nat_pow_eq
  rcases pow3_cases G.node u h3 k with e | e | e
  · exact hne (by rw [← hk, e])
  · exact key u hu v hv (by rw [← hk, e])
  · exact key v hv u hu (by rw [← hk, e, h3])

end FourColor

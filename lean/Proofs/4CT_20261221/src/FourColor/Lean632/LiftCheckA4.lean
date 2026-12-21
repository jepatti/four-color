import FourColor.Lean632.LiftCheckA
import FourColor.Lean632.EmbedLiftA4

/-!
# Deciding `NoLongLiftA4` for a configuration

`LiftCheckA`'s check with the near matrix extended to inner distance four
(`dist4`: adjacent to kernel faces `k`, `n` joined through a kernel face `m`).
`noLongLiftA4_of_check` is the soundness theorem; its proof is
`noLongLiftA_of_check`'s with the extra near case.
-/

namespace FourColor

open Hypermap

/-- Positions `p` and `q` are at inner distance four: adjacent to kernel faces
`k` and `n`, both adjacent to a kernel face `m`. -/
def dist4 (R N : ℕ) (rows : List (List Bool)) (p q : ℕ) : Bool :=
  (List.range N).any fun k => decide (R ≤ k) && (rows.getD k []).getD p false &&
    (List.range N).any fun m => decide (R ≤ m) && (rows.getD k []).getD m false &&
      (List.range N).any fun n => decide (R ≤ n) && (rows.getD m []).getD n false &&
        (rows.getD n []).getD q false

/-- Near to distance four. -/
def nearPair4 (R N : ℕ) (rows : List (List Bool)) (p q : ℕ) : Bool :=
  nearPair R N rows p q || dist4 R N rows p q

/-- The near matrix to distance four. -/
def nearMatrix4 (R N : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  (List.range N).map fun p => (List.range N).map fun q => nearPair4 R N rows p q

/-- The check, with the adjacency rows and near matrix given as certificates. -/
def liftCheckA4 (cf : Config) (rows M : List (List Bool)) : Bool :=
  rows == adjRows cf.prog &&
    M == nearMatrix4 (cprsize cf.prog) (cprsize cf.prog + cpksize cf.prog) rows &&
    liftOKL (liftLkA (cprsize cf.prog) M) (liftDarts cf)

/-- **The check decides `NoLongLiftA4`.** -/
theorem noLongLiftA4_of_check {cf : Config} (hcfg : ConfigProg cf.prog)
    {rows M : List (List Bool)} (hchk : liftCheckA4 cf rows M = true) :
    (cfmap cf).map.NoLongLiftA4 (cfring cf) (cfcontract cf) := by
  classical
  unfold liftCheckA4 at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨hrows, hM⟩, hchk⟩ := hchk
  change (cpmap cf.prog).map.NoLongLiftA4 ((cpmap cf.prog).cpring.reverse)
    (listMask (cfcontractMask cf) (ctrenum cf.prog))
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
  have hLring : ∀ j (hj : j < R), L[j]'(by omega) = (cpmap cp).cpring[j]'(by omega) :=
    fun j hj => List.getElem_append_left (by omega)
  -- ring faces have small positions
  have hring : ∀ a, G.Fband (cpmap cp).cpring.reverse a → pos a < R := by
    intro a ⟨z, hz, haz⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hz)
    have hjL : j < L.length := by rw [hL, List.length_append]; omega
    rw [hpos_eq a j hjL (by rw [hLring j (by omega)]; exact haz)]
    omega
  -- faces at positions `≥ R` are kernel faces
  have hker : ∀ k (hk : k < L.length), R ≤ k → G.Kernel (cpmap cp).cpring.reverse L[k] := by
    intro k hk hRk ⟨z, hz, hkz⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hz)
    rw [← hLring j (by omega)] at hkz
    exact hpw j k (by omega) hk (by omega) hkz.symm
  -- row bits are adjacencies
  have hadj : ∀ k p (hk : k < L.length) (hp : p < L.length),
      ((rows.getD k []).getD p false = true) → G.Adj L[k] L[p] := by
    intro k p hk hp hb
    rw [hrows, adjRows, getD_range_map (by omega)] at hb
    exact adj_of_adjRow hcfg (by omega) (by omega) hb
  -- a near pair of positions is near
  have hnear : ∀ a b, nearPair4 R N rows (pos a) (pos b) = true →
      G.Near4 (cpmap cp).cpring.reverse a b := by
    intro a b hnb4
    have ha : G.CFace a (L[pos a]'(hpos a)) := hposf a
    have hb : G.CFace b (L[pos b]'(hpos b)) := hposf b
    simp only [nearPair4, Bool.or_eq_true] at hnb4
    rcases hnb4 with hnb | hnb
    swap
    · simp only [dist4, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hnb
      obtain ⟨k, hkN, ⟨⟨hRk, hka⟩, m, hmN, ⟨⟨hRm, hkm⟩, n, hnN, ⟨⟨hRn, hmn⟩, hnb⟩⟩⟩⟩ := hnb
      have hkL : k < L.length := by omega
      have hmL : m < L.length := by omega
      have hnL : n < L.length := by omega
      exact Or.inr ⟨L[k], L[m], L[n], hker k hkL hRk, hker m hmL hRm, hker n hnL hRn,
        (adj_congr_right ha _).mpr (hadj k _ hkL (hpos a) hka), hadj k m hkL hmL hkm,
        hadj m n hmL hnL hmn, (adj_congr_right hb _).mpr (hadj n _ hnL (hpos b) hnb)⟩
    apply Or.inl
    have ha : G.CFace a (L[pos a]'(hpos a)) := hposf a
    have hb : G.CFace b (L[pos b]'(hpos b)) := hposf b
    simp only [nearPair, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Bool.or_eq_true] at hnb
    obtain ⟨k, hkN, ⟨hRk, hka⟩, hrest⟩ := hnb
    have hkL : k < L.length := by omega
    have hka' : G.Adj L[k] a := (adj_congr_right ha _).mpr (hadj k _ hkL (hpos a) hka)
    rcases hrest with hkb | ⟨m, hmN, ⟨hRm, hkm⟩, hmb⟩
    · refine Or.inl ⟨L[k], hker k hkL hRk, hka', ?_⟩
      exact (adj_congr_right hb _).mpr (hadj k _ hkL (hpos b) hkb)
    · have hmL : m < L.length := by omega
      obtain ⟨z, hkz, hzm⟩ := hadj k m hkL hmL hkm
      have hmb' : G.Adj L[m] b := (adj_congr_right hb _).mpr (hadj m _ hmL (hpos b) hmb)
      refine Or.inr ⟨z, (Kernel.congr hkz).mp (hker k hkL hRk),
        (Kernel.congr hzm).mpr (hker m hmL hRm), (adj_congr_left hkz _).mp hka',
        (adj_congr_left hzm.symm _).mp hmb'⟩
  -- band bits of a contracted edge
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
  -- the lifted path
  intro y₁ y₂ y₃ y₄ hy₁ hy₂ hy₃ hy₄ hn₁ hn₂ hn₃ hl₁ hl₂ hl₃ hs
  obtain ⟨i₁, hi₁, hc₁, hd₁⟩ := hdart y₁ hy₁
  obtain ⟨i₂, hi₂, hc₂, hd₂⟩ := hdart y₂ hy₂
  obtain ⟨i₃, hi₃, hc₃, hd₃⟩ := hdart y₃ hy₃
  obtain ⟨i₄, hi₄, hc₄, hd₄⟩ := hdart y₄ hy₄
  simp only [Hypermap.Simple, List.pairwise_cons, List.mem_cons, List.mem_singleton,
    forall_eq_or_imp, forall_eq] at hs
  have hne_of : ∀ {a b : (cpmap cp).Dart}, ¬ G.CFace a b → a ≠ b :=
    fun h he => h (he ▸ Equiv.Perm.SameCycle.refl _ _)
  have hidx : ∀ {a b : (cpmap cp).Dart} {i j : ℕ} (hi : i < E.length) (hj : j < E.length),
      (a = E[i] ∨ a = G.edge E[i]) → (b = E[j] ∨ b = G.edge E[j]) → a ≠ b →
      b ≠ G.edge a → i ≠ j := by
    intro a b i j hi hj ha hb hab hba hij
    subst hij
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hba rfl
    · exact hba (hplain.edge_edge _).symm
    · exact hab rfl
  have hlk : ∀ {a b : (cpmap cp).Dart}, G.LiftLinkA4 (cpmap cp).cpring.reverse a b →
      liftLkA R M (pos a) (pos b) = true := by
    intro a b hab
    rcases hab with hab | ⟨ha, hb, hnn⟩
    · have : pos a = pos b := hpos_eq a (pos b) (hpos b) (hab.trans (hposf b))
      simp [liftLkA, this]
    · have hMf : (M.getD (pos a) []).getD (pos b) false = false := by
        by_contra hc
        rw [Bool.not_eq_false, hM, nearMatrix4,
          getD_getD_range_map (by have := hpos a; omega) (by have := hpos b; omega)] at hc
        exact hnn (hnear a b hc)
      simp only [liftLkA, hMf, decide_eq_true (hring a ha), decide_eq_true (hring b hb)]
      simp
  refine liftOKL_sound hchk hd₁ hd₂ hd₃ hd₄
    (hidx hi₁ hi₂ hc₁ hc₂ (hne_of hs.1.1) hn₁)
    (hidx hi₂ hi₃ hc₂ hc₃ (hne_of hs.2.1.1) hn₂)
    (hidx hi₃ hi₄ hc₃ hc₄ (hne_of hs.2.2.1.1) hn₃)
    (hlk hl₁) (hlk hl₂) (hlk hl₃) ?_
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    List.nodup_nil, not_or, or_false]
  refine ⟨⟨hpos_ne _ _ hs.1.1, hpos_ne _ _ hs.1.2.1, hpos_ne _ _ hs.1.2.2.1,
      hpos_ne _ _ hs.1.2.2.2.1⟩,
    ⟨hpos_ne _ _ hs.2.1.1, hpos_ne _ _ hs.2.1.2.1, hpos_ne _ _ hs.2.1.2.2.1⟩,
    ⟨hpos_ne _ _ hs.2.2.1.1, hpos_ne _ _ hs.2.2.1.2.1⟩,
    hpos_ne _ _ hs.2.2.2.1.1, ?_⟩
  all_goals simp

end FourColor

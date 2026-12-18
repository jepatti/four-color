import Lean632.LemmaB5X
import Lean632.LiftCheckB5

/-!
# Deciding `NoLongLiftB₅X` for a configuration

`liftCheckB5` with a list `ex` of exempt face positions (positions in
`cpring ++ cpker`): apex choices on those faces are not looked at.  The exempt darts are the
darts on those faces (`exemptAt`).  `noLongLiftB5X_of_check` is the soundness theorem; the
caller shows separately that the exempt faces are kernel faces that are not pentagons
(`KerArity.exemptAt_ok`).
-/

namespace FourColor

open Hypermap

/-- The darts on the faces at the positions `ex` of `cpring ++ cpker`. -/
def exemptAt (cp : CProg) (ex : List ℕ) (a : (cpmap cp).Dart) : Prop :=
  ∃ s ∈ ex, ∃ z, ((cpmap cp).cpring ++ cpker cp)[s]? = some z ∧ (cpmap cp).map.CFace a z

/-- The adjacency rows with the columns `ex` cleared. -/
def maskRows (ex : List ℕ) (N : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  (List.range N).map fun t => (List.range N).map fun p =>
    (rows.getD t []).getD p false && !ex.contains p

/-- The check with exempt apex positions. -/
def liftCheckB5X (cf : Config) (rows M : List (List Bool)) (ex : List ℕ) : Bool :=
  rows == adjRows cf.prog &&
    M == nearMatrix5 (cprsize cf.prog) (cprsize cf.prog + cpksize cf.prog) rows &&
    liftOK5L (liftLkA (cprsize cf.prog) M) (liftDarts cf) &&
    apexOK (liftLkA (cprsize cf.prog) M)
      (maskRows ex (cprsize cf.prog + cpksize cf.prog) rows)
      (cprsize cf.prog + cpksize cf.prog) (liftDarts cf)

/-- **The check decides `NoLongLiftB₅X`**, the exempt darts being those on the faces at the
positions `ex`. -/
theorem noLongLiftB5X_of_check {cf : Config} (hcfg : ConfigProg cf.prog)
    {rows M : List (List Bool)} {ex : List ℕ} (hchk : liftCheckB5X cf rows M ex = true) :
    (cfmap cf).map.NoLongLiftB₅X (cfring cf) (cfcontract cf) (exemptAt cf.prog ex) := by
  classical
  unfold liftCheckB5X at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hrows, hM⟩, hchk5⟩, hchkB⟩ := hchk
  change (cpmap cf.prog).map.NoLongLiftB₅X ((cpmap cf.prog).cpring.reverse)
    (listMask (cfcontractMask cf) (ctrenum cf.prog)) (exemptAt cf.prog ex)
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
  have hrowbit0 : ∀ a b, G.Adj a b → (rows.getD (pos b) []).getD (pos a) false = true := by
    intro a b hab
    rw [hrows, adjRows, getD_range_map (by have := hpos b; omega)]
    refine adjRow_of_adj hcfg (by have := hpos b; omega) (by have := hpos a; omega) ?_
    exact (adj_congr_left (hposf a) _).mp ((adj_congr_right (hposf b) _).mp hab)
  have hnear5 : ∀ a b, nearPair5 R N rows (pos a) (pos b) = true →
      G.Near5 (cpmap cp).cpring.reverse a b := by
    intro a b hnb5
    have ha : G.CFace a (L[pos a]'(hpos a)) := hposf a
    have hb : G.CFace b (L[pos b]'(hpos b)) := hposf b
    simp only [nearPair5, Bool.or_eq_true] at hnb5
    rcases hnb5 with hnb | hnb
    · exact Or.inl (hnear a b hnb)
    · simp only [dist5, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq, Bool.not_eq_true'] at hnb
      obtain ⟨k, hkN, ⟨⟨hRk, hka⟩, m, hmN, ⟨⟨hRm, hkm⟩, n, hnN, ⟨⟨hRn, hmn⟩, t, htN,
        ⟨⟨⟨hRt, hnt⟩, htb⟩, hna⟩⟩⟩⟩⟩ := hnb
      have hkL : k < L.length := by omega
      have hmL : m < L.length := by omega
      have hnL : n < L.length := by omega
      have htL : t < L.length := by omega
      refine Or.inr ⟨L[k], L[m], L[n], L[t], hker k hkL hRk, hker m hmL hRm, hker n hnL hRn,
        hker t htL hRt,
        (adj_congr_right ha _).mpr (hadj k _ hkL (hpos a) hka), hadj k m hkL hmL hkm,
        hadj m n hmL hnL hmn, hadj n t hnL htL hnt,
        (adj_congr_right hb _).mpr (hadj t _ htL (hpos b) htb), ?_⟩
      intro x hkx hmx hnx htx
      have bit : ∀ j (hj : j < L.length), G.Adj L[j] x →
          (rows.getD j []).getD (pos x) false = true := by
        intro j hj hjx
        have h1 := hrowbit0 x L[j] (hplain.adj_symm hjx)
        rwa [hpos_eq L[j] j hj (Equiv.Perm.SameCycle.refl _ _)] at h1
      have hany : ((List.range N).any fun x => (rows.getD k []).getD x false &&
            (rows.getD m []).getD x false && (rows.getD n []).getD x false &&
            (rows.getD t []).getD x false) = true := by
        rw [List.any_eq_true]
        refine ⟨pos x, List.mem_range.mpr (by have := hpos x; omega), ?_⟩
        rw [bit k hkL hkx, bit m hmL hmx, bit n hnL hnx, bit t htL htx]
        rfl
      rw [hany] at hna
      exact Bool.noConfusion hna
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
  have hlk : ∀ {a b : (cpmap cp).Dart}, G.LiftLinkA5 (cpmap cp).cpring.reverse a b →
      liftLkA R M (pos a) (pos b) = true := by
    intro a b hab
    rcases hab with hab | ⟨ha, hb, hnn⟩
    · have : pos a = pos b := hpos_eq a (pos b) (hpos b) (hab.trans (hposf b))
      simp [liftLkA, this]
    · have hMf : (M.getD (pos a) []).getD (pos b) false = false := by
        by_contra hc
        rw [Bool.not_eq_false, hM, nearMatrix5,
          getD_getD_range_map (by have := hpos a; omega) (by have := hpos b; omega)] at hc
        exact hnn (hnear5 a b hc)
      simp only [liftLkA, hMf, decide_eq_true (hring a ha), decide_eq_true (hring b hb)]
      simp
  -- row bits for actual adjacencies
  have hrowbit : ∀ a b, G.Adj a b → (rows.getD (pos b) []).getD (pos a) false = true := by
    intro a b hab
    rw [hrows, adjRows, getD_range_map (by have := hpos b; omega)]
    refine adjRow_of_adj hcfg (by have := hpos b; omega) (by have := hpos a; omega) ?_
    exact (adj_congr_left (hposf a) _).mp ((adj_congr_right (hposf b) _).mp hab)
  have hcubq : G.Quasicubic (cpmap cp).cpring := cpmap_cubic hcfg.cubicProg
  have hoffr : ∀ y ∈ G.insertE (listMask (cfcontractMask cf) E), y ∉ (cpmap cp).cpring := by
    intro y hy hyr
    exact notMem_cfring_of_mem_insertE_cfcontract hcfg hy (List.mem_reverse.mpr hyr)
  have hedgeI : ∀ y ∈ G.insertE (listMask (cfcontractMask cf) E),
      G.edge y ∈ G.insertE (listMask (cfcontractMask cf) E) := by
    intro y hy
    obtain ⟨u, hu, hyu⟩ := (mem_insertE hplain).mp hy
    exact (mem_insertE hplain).mpr ⟨u, hu, Equiv.Perm.sameCycle_apply_left.mpr hyu⟩
  refine ⟨?_, ?_⟩
  · -- no five-dart lifted path
    intro y₁ y₂ y₃ y₄ y₅ hy₁ hy₂ hy₃ hy₄ hy₅ hn₁ hn₂ hn₃ hn₄ hl₁ hl₂ hl₃ hl₄ hs
    obtain ⟨i₁, hi₁, hc₁, hd₁⟩ := hdart y₁ hy₁
    obtain ⟨i₂, hi₂, hc₂, hd₂⟩ := hdart y₂ hy₂
    obtain ⟨i₃, hi₃, hc₃, hd₃⟩ := hdart y₃ hy₃
    obtain ⟨i₄, hi₄, hc₄, hd₄⟩ := hdart y₄ hy₄
    obtain ⟨i₅, hi₅, hc₅, hd₅⟩ := hdart y₅ hy₅
    have hp := List.pairwise_iff_getElem.mp hs
    have hq : ∀ (i j : ℕ) (hi : i < 6) (hj : j < 6), i < j →
        ¬ G.CFace ([y₁, y₂, y₃, y₄, y₅, G.edge y₅][i]'(by simpa using hi))
          ([y₁, y₂, y₃, y₄, y₅, G.edge y₅][j]'(by simpa using hj)) :=
      fun i j hi hj hij => hp i j (by simpa using hi) (by simpa using hj) hij
    refine liftOK5L_sound hchk5 hd₁ hd₂ hd₃ hd₄ hd₅
      (hidx hi₁ hi₂ hc₁ hc₂ (hne_of (hq 0 1 (by decide) (by decide) (by decide))) hn₁)
      (hidx hi₂ hi₃ hc₂ hc₃ (hne_of (hq 1 2 (by decide) (by decide) (by decide))) hn₂)
      (hidx hi₃ hi₄ hc₃ hc₄ (hne_of (hq 2 3 (by decide) (by decide) (by decide))) hn₃)
      (hidx hi₄ hi₅ hc₄ hc₅ (hne_of (hq 3 4 (by decide) (by decide) (by decide))) hn₄)
      (hlk hl₁) (hlk hl₂) (hlk hl₃) (hlk hl₄) ?_
    rw [List.nodup_iff_pairwise_ne]
    exact List.Pairwise.map pos (fun a b h => hpos_ne a b h) hs
  · -- no apex choice
    intro y₁ y₂ y₃ y₄ hy₁ hy₂ hy₃ hy₄ hn₁ hn₂ hn₃ hl₁ hl₂ hl₃ hs b₁ b₂ b₃ b₄ ha₁ ha₂ ha₃ ha₄
      hbl hbf hbx
    obtain ⟨i₁, hi₁, hc₁, hd₁⟩ := hdart y₁ hy₁
    obtain ⟨i₂, hi₂, hc₂, hd₂⟩ := hdart y₂ hy₂
    obtain ⟨i₃, hi₃, hc₃, hd₃⟩ := hdart y₃ hy₃
    obtain ⟨i₄, hi₄, hc₄, hd₄⟩ := hdart y₄ hy₄
    have hp := List.pairwise_iff_getElem.mp hs
    have hq : ∀ (i j : ℕ) (hi : i < 5) (hj : j < 5), i < j →
        ¬ G.CFace ([y₁, y₂, y₃, y₄, G.edge y₄][i]'(by simpa using hi))
          ([y₁, y₂, y₃, y₄, G.edge y₄][j]'(by simpa using hj)) :=
      fun i j hi hj hij => hp i j (by simpa using hi) (by simpa using hj) hij
    -- an apex is a common neighbour of the two faces of its edge
    have hcn : ∀ y b, y ∈ G.insertE (listMask (cfcontractMask cf) E) → G.Apex₅ y b →
        ¬ exemptAt cp ex b →
        pos b ∈ commonNbrs (maskRows ex N rows) N (pos y) (pos (G.edge y)) := by
      intro y b hy hb hnx
      have h3 : ∀ z, z ∈ G.insertE (listMask (cfcontractMask cf) E) →
          G.node (G.node (G.node z)) = z := fun z hz => hcubq.node_node_node (hoffr z hz)
      have hadj : G.Adj b y ∧ G.Adj b (G.edge y) := by
        rcases hb with rfl | rfl
        · exact ⟨hplain.adj_symm (adj_node_self hplain y),
            hplain.adj_symm (adj_edge_node y (h3 y hy))⟩
        · have h1 := adj_edge_node (G.edge y) (h3 _ (hedgeI y hy))
          rw [hplain.edge_edge] at h1
          exact ⟨hplain.adj_symm h1, hplain.adj_symm (adj_node_self hplain (G.edge y))⟩
      have hexb : ex.contains (pos b) = false := by
        by_contra hc
        rw [Bool.not_eq_false, List.contains_iff_mem] at hc
        exact hnx ⟨pos b, hc, L[pos b]'(hpos b), List.getElem?_eq_getElem (hpos b), hposf b⟩
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (by have := hpos b; omega), ?_⟩
      rw [maskRows, getD_getD_range_map (by have := hpos y; omega) (by have := hpos b; omega),
        getD_getD_range_map (by have := hpos (G.edge y); omega) (by have := hpos b; omega),
        hrowbit b y hadj.1, hrowbit b (G.edge y) hadj.2, hexb]
      rfl
    refine apexOK_sound hchkB hd₁ hd₂ hd₃ hd₄
      (hidx hi₁ hi₂ hc₁ hc₂ (hne_of (hq 0 1 (by decide) (by decide) (by decide))) hn₁)
      (hidx hi₂ hi₃ hc₂ hc₃ (hne_of (hq 1 2 (by decide) (by decide) (by decide))) hn₂)
      (hidx hi₃ hi₄ hc₃ hc₄ (hne_of (hq 2 3 (by decide) (by decide) (by decide))) hn₃)
      (hlk hl₁) (hlk hl₂) (hlk hl₃) ?_
      (hcn y₁ b₁ hy₁ ha₁ (hbx _ (by simp))) (hcn y₂ b₂ hy₂ ha₂ (hbx _ (by simp)))
      (hcn y₃ b₃ hy₃ ha₃ (hbx _ (by simp))) (hcn y₄ b₄ hy₄ ha₄ (hbx _ (by simp))) ?_ ?_
    · rw [List.nodup_iff_pairwise_ne]
      exact List.Pairwise.map pos (fun a b h => hpos_ne a b h) hs
    · intro a ha b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      have hall : ∀ x ∈ [b₁, b₂, b₃, b₄], ∀ y ∈ [b₁, b₂, b₃, b₄],
          liftLkA R M (pos x) (pos y) = true := fun x hx y hy => hlk (hbl x hx y hy)
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        exact hall _ (by simp) _ (by simp)
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      have hnot : ∀ x ∈ [b₁, b₂, b₃, b₄], ∀ y ∈ [y₁, y₂, y₃, y₄, G.edge y₄],
          pos x ≠ pos y := fun x hx y hy => hpos_ne _ _ (hbf x hx y hy)
      have key : ∀ x ∈ [b₁, b₂, b₃, b₄],
          pos x ∉ [pos y₁, pos y₂, pos y₃, pos y₄, pos (G.edge y₄)] := by
        intro x hx hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h
        · exact hnot x hx y₁ (by simp) h
        · exact hnot x hx y₂ (by simp) h
        · exact hnot x hx y₃ (by simp) h
        · exact hnot x hx y₄ (by simp) h
        · exact hnot x hx _ (by simp) h
      rcases ha with rfl | rfl | rfl | rfl <;> exact key _ (by simp)

end FourColor

#print axioms FourColor.noLongLiftB5X_of_check

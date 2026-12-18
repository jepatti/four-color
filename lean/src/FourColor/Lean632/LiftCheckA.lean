import FourColor.Lean632.EmbedLiftA
import FourColor.Lean632.LiftCheck

/-!
# Deciding `NoLongLiftA` for a configuration

As in `LiftCheck`, faces of `cpmap cp` are numbered by `L = cpring ++ cpker`
(ring faces first, `R` of them, then `K` kernel faces).  `adjRow cp k` is the
port's adjacency mask `cpadj` run on the single face `k`: bit `p` says face `p`
is adjacent to face `k`.  `nearPair` says two positions are near in the sense
of `Near`: both adjacent to one kernel face, or adjacent to two adjacent kernel
faces.  The check takes the rows and the near matrix as literal certificates
(so the kernel evaluates them once) and compares them with their definitions.
-/

namespace FourColor

open Hypermap

/-- The mask selecting position `k` of `cpring ++ cpker`. -/
def posMask (R K k : ℕ) : CfMask :=
  ⟨(singleMask (R + K) k).take R, (singleMask (R + K) k).drop R⟩

/-- The faces adjacent to face `k`, as a mask over `cpring ++ cpker`. -/
def adjRow (cp : CProg) (k : ℕ) : List Bool :=
  (cpadj (posMask (cprsize cp) (cpksize cp) k) cp).ring
    ++ (cpadj (posMask (cprsize cp) (cpksize cp) k) cp).kernel

/-- All adjacency rows. -/
def adjRows (cp : CProg) : List (List Bool) :=
  (List.range (cprsize cp + cpksize cp)).map (adjRow cp)

/-- Positions `p` and `q` are near: adjacent to one kernel face `k`, or to two
adjacent kernel faces `k`, `m`. -/
def nearPair (R N : ℕ) (rows : List (List Bool)) (p q : ℕ) : Bool :=
  (List.range N).any fun k => decide (R ≤ k) && (rows.getD k []).getD p false &&
    ((rows.getD k []).getD q false || (List.range N).any fun m =>
      decide (R ≤ m) && (rows.getD k []).getD m false && (rows.getD m []).getD q false)

/-- The near matrix. -/
def nearMatrix (R N : ℕ) (rows : List (List Bool)) : List (List Bool) :=
  (List.range N).map fun p => (List.range N).map fun q => nearPair R N rows p q

/-- Linked with near ring faces kept apart. -/
def liftLkA (R : ℕ) (M : List (List Bool)) (h t : ℕ) : Bool :=
  h == t || (decide (h < R) && decide (t < R) && !(M.getD h []).getD t false)

/-- `liftOK` for any link test. -/
def liftOKL (lk : ℕ → ℕ → Bool) (ds : List (ℕ × ℕ × ℕ)) : Bool :=
  ds.all fun d₁ => ds.all fun d₂ =>
    !(d₁.1 != d₂.1 && lk d₁.2.2 d₂.2.1) || ds.all fun d₃ =>
      !(d₂.1 != d₃.1 && lk d₂.2.2 d₃.2.1) || ds.all fun d₄ =>
        !(d₃.1 != d₄.1 && lk d₃.2.2 d₄.2.1 &&
          [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₄.2.2].Nodup)

/-- The check, with the adjacency rows and near matrix given as certificates. -/
def liftCheckA (cf : Config) (rows M : List (List Bool)) : Bool :=
  rows == adjRows cf.prog &&
    M == nearMatrix (cprsize cf.prog) (cprsize cf.prog + cpksize cf.prog) rows &&
    liftOKL (liftLkA (cprsize cf.prog) M) (liftDarts cf)

theorem liftOKL_sound {lk : ℕ → ℕ → Bool} {ds : List (ℕ × ℕ × ℕ)}
    (hok : liftOKL lk ds = true)
    {d₁ d₂ d₃ d₄ : ℕ × ℕ × ℕ} (h₁ : d₁ ∈ ds) (h₂ : d₂ ∈ ds) (h₃ : d₃ ∈ ds) (h₄ : d₄ ∈ ds)
    (e₁₂ : d₁.1 ≠ d₂.1) (e₂₃ : d₂.1 ≠ d₃.1) (e₃₄ : d₃.1 ≠ d₄.1)
    (l₁₂ : lk d₁.2.2 d₂.2.1 = true) (l₂₃ : lk d₂.2.2 d₃.2.1 = true)
    (l₃₄ : lk d₃.2.2 d₄.2.1 = true)
    (hnd : [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₄.2.2].Nodup) : False := by
  unfold liftOKL at hok
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hok d₁ h₁) d₂ h₂
  have hA : (d₁.1 != d₂.1 && lk d₁.2.2 d₂.2.1) = true := by simp [e₁₂, l₁₂]
  rw [hA, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 d₃ h₃
  have hB : (d₂.1 != d₃.1 && lk d₂.2.2 d₃.2.1) = true := by simp [e₂₃, l₂₃]
  rw [hB, Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 d₄ h₄
  have hC : (d₃.1 != d₄.1 && lk d₃.2.2 d₄.2.1 &&
      decide [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₄.2.2].Nodup) = true := by
    simp [e₃₄, l₃₄, hnd]
  rw [hC] at h4
  exact absurd h4 (by simp)

/-! ### List lemmas -/

theorem mem_listMask_of_getD {α : Type*} : ∀ (m : List Bool) (l : List α) (p : ℕ)
    (hp : p < l.length), m.getD p false = true → l[p] ∈ listMask m l
  | [], _, p, _, h => by simp at h
  | _ :: _, [], p, hp, _ => absurd hp (by simp)
  | true :: m, x :: l, 0, _, _ => by simp [listMask]
  | false :: m, x :: l, 0, _, h => by simp at h
  | b :: m, x :: l, p + 1, hp, h => by
      have ih := mem_listMask_of_getD m l p (by simpa using hp) (by simpa using h)
      cases b <;> simp [listMask, ih]

theorem getD_getD_range_map {f : ℕ → ℕ → Bool} {N p q : ℕ} (hp : p < N) (hq : q < N) :
    (((List.range N).map fun p => (List.range N).map fun q => f p q).getD p []).getD q false
      = f p q := by
  simp [List.getD_eq_getElem?_getD, hp, hq]

theorem getD_range_map {f : ℕ → List Bool} {N k : ℕ} (hk : k < N) :
    ((List.range N).map f).getD k [] = f k := by
  simp [List.getD_eq_getElem?_getD, hk]

/-! ### Soundness -/

section Sound

variable {cp : CProg} (hcfg : ConfigProg cp)
include hcfg

/-- The single-position mask selects exactly that face. -/
theorem cpmask_posMask {k : ℕ} (hk : k < cprsize cp + cpksize cp) :
    (posMask (cprsize cp) (cpksize cp) k).Proper cp ∧
      cpmask (posMask (cprsize cp) (cpksize cp) k) cp
        = [((cpmap cp).cpring ++ cpker cp)[k]'(by
            rw [List.length_append, size_ring_cpmap, size_cpker hcfg]; exact hk)] := by
  have hsl := length_singleMask (cprsize cp + cpksize cp) k
  refine ⟨⟨by simp [posMask, hsl], by simp [posMask, hsl]⟩, ?_⟩
  unfold cpmask posMask
  rw [← listMask_append _ _ (by simp [hsl, size_ring_cpmap]), List.take_append_drop]
  exact listMask_singleMask _ k _ _
    (by rw [List.length_append, size_ring_cpmap, size_cpker hcfg])

/-- A row bit is an adjacency. -/
theorem adj_of_adjRow {k p : ℕ} (hk : k < cprsize cp + cpksize cp)
    (hp : p < cprsize cp + cpksize cp) (hbit : (adjRow cp k).getD p false = true) :
    (cpmap cp).map.Adj
      (((cpmap cp).cpring ++ cpker cp)[k]'(by
            rw [List.length_append, size_ring_cpmap, size_cpker hcfg]; exact hk))
      (((cpmap cp).cpring ++ cpker cp)[p]'(by
            rw [List.length_append, size_ring_cpmap, size_cpker hcfg]; exact hp)) := by
  obtain ⟨hprop, hmask⟩ := cpmask_posMask hcfg hk
  have hprop' := cpadj_proper cp _ hprop
  have hmem : ((cpmap cp).cpring ++ cpker cp)[p]'(by
        rw [List.length_append, size_ring_cpmap, size_cpker hcfg]; exact hp)
      ∈ cpmask (cpadj (posMask (cprsize cp) (cpksize cp) k) cp) cp := by
    unfold cpmask
    rw [← listMask_append _ _ (by rw [hprop'.1, size_ring_cpmap])]
    exact mem_listMask_of_getD _ _ _ _ hbit
  obtain ⟨y, hy, hadj⟩ := (cpmask_adj hcfg hprop _).mp ⟨_, hmem, Equiv.Perm.SameCycle.refl _ _⟩
  rw [hmask, List.mem_singleton] at hy
  subst hy
  exact (cpmap_plain hcfg.cubicProg).adj_symm hadj

end Sound

/-- **The check decides `NoLongLiftA`.** -/
theorem noLongLiftA_of_check {cf : Config} (hcfg : ConfigProg cf.prog)
    {rows M : List (List Bool)} (hchk : liftCheckA cf rows M = true) :
    (cfmap cf).map.NoLongLiftA (cfring cf) (cfcontract cf) := by
  classical
  unfold liftCheckA at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨hrows, hM⟩, hchk⟩ := hchk
  change (cpmap cf.prog).map.NoLongLiftA ((cpmap cf.prog).cpring.reverse)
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
  have hnear : ∀ a b, nearPair R N rows (pos a) (pos b) = true →
      G.Near (cpmap cp).cpring.reverse a b := by
    intro a b hnb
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
  have hlk : ∀ {a b : (cpmap cp).Dart}, G.LiftLinkA (cpmap cp).cpring.reverse a b →
      liftLkA R M (pos a) (pos b) = true := by
    intro a b hab
    rcases hab with hab | ⟨ha, hb, hnn⟩
    · have : pos a = pos b := hpos_eq a (pos b) (hpos b) (hab.trans (hposf b))
      simp [liftLkA, this]
    · have hMf : (M.getD (pos a) []).getD (pos b) false = false := by
        by_contra hc
        rw [Bool.not_eq_false, hM, nearMatrix,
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

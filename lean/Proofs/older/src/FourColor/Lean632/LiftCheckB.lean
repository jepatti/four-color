import FourColor.Lean632.LemmaB
import FourColor.Lean632.LiftCheckA

/-!
# Deciding `NoLongLiftB` for a configuration

Two checks on the lifted darts of `LiftCheck`, with the finer links of
`liftLkA` (Lemma A):

* `liftOK5L` — no five lifted darts form a lifted path;
* `apexOK` — for every lifted path of four darts and every choice of a common
  neighbour `cᵢ` of the two faces of each dart's edge (an apex is one), the
  `cᵢ` are not pairwise linked or one of them is a face of the path.

`noLongLiftB_of_check` is the soundness theorem.
-/

namespace FourColor

open Hypermap

/-- No five lifted darts form a lifted path. -/
def liftOK5L (lk : ℕ → ℕ → Bool) (ds : List (ℕ × ℕ × ℕ)) : Bool :=
  ds.all fun d₁ => ds.all fun d₂ =>
    !(d₁.1 != d₂.1 && lk d₁.2.2 d₂.2.1) || ds.all fun d₃ =>
      !(d₂.1 != d₃.1 && lk d₂.2.2 d₃.2.1) || ds.all fun d₄ =>
        !(d₃.1 != d₄.1 && lk d₃.2.2 d₄.2.1) || ds.all fun d₅ =>
          !(d₄.1 != d₅.1 && lk d₄.2.2 d₅.2.1 &&
            [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₅.2.1, d₅.2.2].Nodup)

/-- The faces adjacent to both faces `t` and `h`. -/
def commonNbrs (rows : List (List Bool)) (N t h : ℕ) : List ℕ :=
  (List.range N).filter fun p => (rows.getD t []).getD p false && (rows.getD h []).getD p false

/-- No apex choice for one four-dart path. -/
def apexFree (lk : ℕ → ℕ → Bool) (rows : List (List Bool)) (N : ℕ)
    (d₁ d₂ d₃ d₄ : ℕ × ℕ × ℕ) : Bool :=
  (commonNbrs rows N d₁.2.1 d₁.2.2).all fun c₁ => (commonNbrs rows N d₂.2.1 d₂.2.2).all fun c₂ =>
    (commonNbrs rows N d₃.2.1 d₃.2.2).all fun c₃ =>
      (commonNbrs rows N d₄.2.1 d₄.2.2).all fun c₄ =>
        !(([c₁, c₂, c₃, c₄].all fun a => [c₁, c₂, c₃, c₄].all fun b => lk a b) &&
          [c₁, c₂, c₃, c₄].all fun a => !([d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₄.2.2].contains a))

/-- No four-dart lifted path has an apex choice. -/
def apexOK (lk : ℕ → ℕ → Bool) (rows : List (List Bool)) (N : ℕ)
    (ds : List (ℕ × ℕ × ℕ)) : Bool :=
  ds.all fun d₁ => ds.all fun d₂ =>
    !(d₁.1 != d₂.1 && lk d₁.2.2 d₂.2.1) || ds.all fun d₃ =>
      !(d₂.1 != d₃.1 && lk d₂.2.2 d₃.2.1) || ds.all fun d₄ =>
        !(d₃.1 != d₄.1 && lk d₃.2.2 d₄.2.1 &&
          [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₄.2.2].Nodup) || apexFree lk rows N d₁ d₂ d₃ d₄

/-- The check, with the adjacency rows and near matrix as certificates. -/
def liftCheckB (cf : Config) (rows M : List (List Bool)) : Bool :=
  rows == adjRows cf.prog &&
    M == nearMatrix (cprsize cf.prog) (cprsize cf.prog + cpksize cf.prog) rows &&
    liftOK5L (liftLkA (cprsize cf.prog) M) (liftDarts cf) &&
    apexOK (liftLkA (cprsize cf.prog) M) rows (cprsize cf.prog + cpksize cf.prog) (liftDarts cf)

theorem liftOK5L_sound {lk : ℕ → ℕ → Bool} {ds : List (ℕ × ℕ × ℕ)}
    (hok : liftOK5L lk ds = true)
    {d₁ d₂ d₃ d₄ d₅ : ℕ × ℕ × ℕ} (h₁ : d₁ ∈ ds) (h₂ : d₂ ∈ ds) (h₃ : d₃ ∈ ds) (h₄ : d₄ ∈ ds)
    (h₅ : d₅ ∈ ds) (e₁₂ : d₁.1 ≠ d₂.1) (e₂₃ : d₂.1 ≠ d₃.1) (e₃₄ : d₃.1 ≠ d₄.1)
    (e₄₅ : d₄.1 ≠ d₅.1)
    (l₁₂ : lk d₁.2.2 d₂.2.1 = true) (l₂₃ : lk d₂.2.2 d₃.2.1 = true)
    (l₃₄ : lk d₃.2.2 d₄.2.1 = true) (l₄₅ : lk d₄.2.2 d₅.2.1 = true)
    (hnd : [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₅.2.1, d₅.2.2].Nodup) : False := by
  unfold liftOK5L at hok
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hok d₁ h₁) d₂ h₂
  have hA : (d₁.1 != d₂.1 && lk d₁.2.2 d₂.2.1) = true := by simp [e₁₂, l₁₂]
  rw [hA, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 d₃ h₃
  have hB : (d₂.1 != d₃.1 && lk d₂.2.2 d₃.2.1) = true := by simp [e₂₃, l₂₃]
  rw [hB, Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 d₄ h₄
  have hC : (d₃.1 != d₄.1 && lk d₃.2.2 d₄.2.1) = true := by simp [e₃₄, l₃₄]
  rw [hC, Bool.not_true, Bool.false_or] at h4
  have h5 := List.all_eq_true.mp h4 d₅ h₅
  have hD : (d₄.1 != d₅.1 && lk d₄.2.2 d₅.2.1 &&
      decide [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₅.2.1, d₅.2.2].Nodup) = true := by
    simp [e₄₅, l₄₅, hnd]
  rw [hD] at h5
  exact absurd h5 (by simp)

theorem apexOK_sound {lk : ℕ → ℕ → Bool} {rows : List (List Bool)} {N : ℕ}
    {ds : List (ℕ × ℕ × ℕ)} (hok : apexOK lk rows N ds = true)
    {d₁ d₂ d₃ d₄ : ℕ × ℕ × ℕ} (h₁ : d₁ ∈ ds) (h₂ : d₂ ∈ ds) (h₃ : d₃ ∈ ds) (h₄ : d₄ ∈ ds)
    (e₁₂ : d₁.1 ≠ d₂.1) (e₂₃ : d₂.1 ≠ d₃.1) (e₃₄ : d₃.1 ≠ d₄.1)
    (l₁₂ : lk d₁.2.2 d₂.2.1 = true) (l₂₃ : lk d₂.2.2 d₃.2.1 = true)
    (l₃₄ : lk d₃.2.2 d₄.2.1 = true)
    (hnd : [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₄.2.2].Nodup)
    {c₁ c₂ c₃ c₄ : ℕ} (hc₁ : c₁ ∈ commonNbrs rows N d₁.2.1 d₁.2.2)
    (hc₂ : c₂ ∈ commonNbrs rows N d₂.2.1 d₂.2.2) (hc₃ : c₃ ∈ commonNbrs rows N d₃.2.1 d₃.2.2)
    (hc₄ : c₄ ∈ commonNbrs rows N d₄.2.1 d₄.2.2)
    (hl : ∀ a ∈ [c₁, c₂, c₃, c₄], ∀ b ∈ [c₁, c₂, c₃, c₄], lk a b = true)
    (hf : ∀ a ∈ [c₁, c₂, c₃, c₄], a ∉ [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₄.2.2]) : False := by
  unfold apexOK at hok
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
  rw [hC, Bool.not_true, Bool.false_or] at h4
  unfold apexFree at h4
  have h5 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h4 c₁ hc₁) c₂ hc₂) c₃ hc₃) c₄ hc₄
  have hL : ([c₁, c₂, c₃, c₄].all fun a => [c₁, c₂, c₃, c₄].all fun b => lk a b) = true :=
    List.all_eq_true.mpr fun a ha => List.all_eq_true.mpr fun b hb => hl a ha b hb
  have hF : ([c₁, c₂, c₃, c₄].all fun a =>
      !([d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₄.2.2].contains a)) = true := by
    refine List.all_eq_true.mpr fun a ha => ?_
    have := hf a ha
    simpa using this
  rw [hL, hF] at h5
  exact absurd h5 (by simp)

/-- An actual adjacency is a row bit. -/
theorem adjRow_of_adj {cp : CProg} (hcfg : ConfigProg cp) {k p : ℕ}
    (hk : k < cprsize cp + cpksize cp) (hp : p < cprsize cp + cpksize cp)
    (hadj : (cpmap cp).map.Adj
      (((cpmap cp).cpring ++ cpker cp)[p]'(by
            rw [List.length_append, size_ring_cpmap, size_cpker hcfg]; exact hp))
      (((cpmap cp).cpring ++ cpker cp)[k]'(by
            rw [List.length_append, size_ring_cpmap, size_cpker hcfg]; exact hk))) :
    (adjRow cp k).getD p false = true := by
  obtain ⟨hprop, hmask⟩ := cpmask_posMask hcfg hk
  have hprop' := cpadj_proper cp _ hprop
  obtain ⟨z, hz, hpz⟩ := (cpmask_adj hcfg hprop _).mpr ⟨_, by rw [hmask]; simp, hadj⟩
  have hcm : cpmask (cpadj (posMask (cprsize cp) (cpksize cp) k) cp) cp
      = listMask (adjRow cp k) ((cpmap cp).cpring ++ cpker cp) := by
    unfold cpmask adjRow
    rw [listMask_append _ _ (by rw [hprop'.1, size_ring_cpmap])]
  rw [hcm] at hz
  obtain ⟨p', hp', hbit, rfl⟩ := exists_of_mem_listMask _ _ hz
  have hsimple := List.pairwise_iff_getElem.mp (cpmap_simple hcfg)
  have hpp : p = p' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hsimple p p' _ hp' hlt hpz
    · exact hsimple p' p hp' _ hlt hpz.symm
  subst hpp
  exact hbit

/-- **The check decides `NoLongLiftB`.** -/
theorem noLongLiftB_of_check {cf : Config} (hcfg : ConfigProg cf.prog)
    {rows M : List (List Bool)} (hchk : liftCheckB cf rows M = true) :
    (cfmap cf).map.NoLongLiftB (cfring cf) (cfcontract cf) := by
  classical
  unfold liftCheckB at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨hrows, hM⟩, hchk5⟩, hchkB⟩ := hchk
  change (cpmap cf.prog).map.NoLongLiftB ((cpmap cf.prog).cpring.reverse)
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
      hbl hbf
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
    have hcn : ∀ y b, y ∈ G.insertE (listMask (cfcontractMask cf) E) → G.Apex y b →
        pos b ∈ commonNbrs rows N (pos y) (pos (G.edge y)) := by
      intro y b hy hb
      have h3 : ∀ z, z ∈ G.insertE (listMask (cfcontractMask cf) E) →
          G.node (G.node (G.node z)) = z := fun z hz => hcubq.node_node_node (hoffr z hz)
      have hadj : G.Adj b y ∧ G.Adj b (G.edge y) := by
        rcases hb with rfl | rfl
        · exact ⟨hplain.adj_symm (adj_node_self hplain y),
            hplain.adj_symm (adj_edge_node y (h3 y hy))⟩
        · have h1 := adj_edge_node (G.edge y) (h3 _ (hedgeI y hy))
          rw [hplain.edge_edge] at h1
          exact ⟨hplain.adj_symm h1, hplain.adj_symm (adj_node_self hplain (G.edge y))⟩
      refine List.mem_filter.mpr ⟨List.mem_range.mpr (by have := hpos b; omega), ?_⟩
      rw [hrowbit b y hadj.1, hrowbit b (G.edge y) hadj.2]
      rfl
    refine apexOK_sound hchkB hd₁ hd₂ hd₃ hd₄
      (hidx hi₁ hi₂ hc₁ hc₂ (hne_of (hq 0 1 (by decide) (by decide) (by decide))) hn₁)
      (hidx hi₂ hi₃ hc₂ hc₃ (hne_of (hq 1 2 (by decide) (by decide) (by decide))) hn₂)
      (hidx hi₃ hi₄ hc₃ hc₄ (hne_of (hq 2 3 (by decide) (by decide) (by decide))) hn₃)
      (hlk hl₁) (hlk hl₂) (hlk hl₃) ?_
      (hcn y₁ b₁ hy₁ ha₁) (hcn y₂ b₂ hy₂ ha₂) (hcn y₃ b₃ hy₃ ha₃) (hcn y₄ b₄ hy₄ ha₄) ?_ ?_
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

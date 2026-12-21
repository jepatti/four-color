import FourColor.Lean632.EmbedLift
import FourColor.CfContract

/-!
# Deciding `NoLongLift` for a configuration

Faces of `cpmap cp` are numbered by the face-simple, covering list
`cpring ++ cpker` (ring faces first).  For each contracted edge, the port's
`ctrband` (run on a one-edge mask) gives the positions of the faces it meets.
`liftDarts` lists, for every contracted edge, every ordered pair of distinct
positions in its band; a real contracted dart `y` gives the pair
(face of `y`, face of `edge y`).  `liftOK` then checks that no four of them
form a lifted path.  `noLongLift_of_check` is the soundness theorem.
-/

namespace FourColor

/-- The mask selecting the `i`-th of `n` entries. -/
def singleMask : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, 0 => true :: List.replicate n false
  | n + 1, i + 1 => false :: singleMask n i

/-- The lifted darts of the contract of `cf`: (edge index, tail face, head face). -/
def liftDarts (cf : Config) : List (ℕ × ℕ × ℕ) :=
  (List.range (ctrmsize cf.prog)).flatMap fun i =>
    if (cfcontractMask cf).getD i false then
      let b := ctrband cf.prog (singleMask (ctrmsize cf.prog) i)
      let bits := b.ring ++ b.kernel
      let ps := (List.range bits.length).filter fun p => bits.getD p false
      ps.flatMap fun t => (ps.filter fun h => h != t).map fun h => (i, t, h)
    else []

/-- Linked up to the ring: the same face, or two ring faces. -/
def liftLk (R h t : ℕ) : Bool := h == t || (decide (h < R) && decide (t < R))

/-- No four lifted darts form a lifted path. -/
def liftOK (R : ℕ) (ds : List (ℕ × ℕ × ℕ)) : Bool :=
  ds.all fun d₁ => ds.all fun d₂ =>
    !(d₁.1 != d₂.1 && liftLk R d₁.2.2 d₂.2.1) || ds.all fun d₃ =>
      !(d₂.1 != d₃.1 && liftLk R d₂.2.2 d₃.2.1) || ds.all fun d₄ =>
        !(d₃.1 != d₄.1 && liftLk R d₃.2.2 d₄.2.1 &&
          [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₄.2.2].Nodup)

/-- The check run on a configuration. -/
def liftCheck (cf : Config) : Bool := liftOK (cprsize cf.prog) (liftDarts cf)

/-! ### List lemmas -/

theorem listMask_singleMask {α : Type*} : ∀ (n i : ℕ) (l : List α) (hi : i < l.length),
    n = l.length → listMask (singleMask n i) l = [l[i]]
  | 0, _, l, hi, hn => by rw [← hn] at hi; exact absurd hi (Nat.not_lt_zero _)
  | n + 1, 0, x :: l, _, hn => by
      simp only [singleMask, listMask, List.getElem_cons_zero]
      rw [listMask_eq_nil _ _ fun b hb => List.eq_of_mem_replicate hb]
  | n + 1, i + 1, x :: l, hi, hn => by
      simp only [singleMask, listMask, List.getElem_cons_succ]
      exact listMask_singleMask n i l (by simpa using hi) (by simpa using hn)
  | _ + 1, _, [], hi, _ => absurd hi (by simp)

theorem length_singleMask : ∀ n i, (singleMask n i).length = n
  | 0, _ => rfl
  | n + 1, 0 => by simp [singleMask]
  | n + 1, i + 1 => by simp [singleMask, length_singleMask n i]

theorem exists_of_mem_listMask {α : Type*} : ∀ (m : List Bool) (l : List α) {x : α},
    x ∈ listMask m l → ∃ (p : ℕ) (hp : p < l.length), m.getD p false = true ∧ l[p] = x
  | [], _, x, h => by simp [listMask] at h
  | _ :: _, [], x, h => by simp [listMask] at h
  | true :: m, y :: l, x, h => by
      simp only [listMask, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨0, by simp, rfl, rfl⟩
      · obtain ⟨p, hp, h1, h2⟩ := exists_of_mem_listMask m l h
        exact ⟨p + 1, by simpa using hp, by simpa using h1, by simpa using h2⟩
  | false :: m, y :: l, x, h => by
      simp only [listMask] at h
      obtain ⟨p, hp, h1, h2⟩ := exists_of_mem_listMask m l h
      exact ⟨p + 1, by simpa using hp, by simpa using h1, by simpa using h2⟩

theorem mem_insertE_iff {D : Type*} (G : Hypermap D) : ∀ (l : List D) (y : D),
    y ∈ G.insertE l ↔ ∃ x ∈ l, y = x ∨ y = G.edge x
  | [], y => by simp
  | x :: l, y => by
      rw [Hypermap.insertE_cons]
      simp only [List.mem_cons, mem_insertE_iff G l y]
      constructor
      · rintro (h | h | ⟨z, hz, hz'⟩)
        · exact ⟨x, Or.inl rfl, Or.inl h⟩
        · exact ⟨x, Or.inl rfl, Or.inr h⟩
        · exact ⟨z, Or.inr hz, hz'⟩
      · rintro ⟨z, rfl | hz, hz'⟩
        · rcases hz' with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨z, hz, hz'⟩)

theorem getD_lt {l : List Bool} {p : ℕ} (h : l.getD p false = true) : p < l.length := by
  by_contra hc
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l.length ≤ p)] at h

theorem mem_liftDarts {cf : Config} {i t h : ℕ} (hi : i < ctrmsize cf.prog)
    (hci : (cfcontractMask cf).getD i false = true)
    (ht : ((ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).ring
      ++ (ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).kernel).getD t false = true)
    (hh : ((ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).ring
      ++ (ctrband cf.prog (singleMask (ctrmsize cf.prog) i)).kernel).getD h false = true)
    (hth : t ≠ h) : (i, t, h) ∈ liftDarts cf := by
  unfold liftDarts
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ?_⟩
  simp only [hci, if_true]
  refine List.mem_flatMap.mpr ⟨t, ?_, ?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_range.mpr (getD_lt ht), ht⟩
  · refine List.mem_map.mpr ⟨h, List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr (getD_lt hh), hh⟩
    · simpa using fun h' => hth h'.symm

theorem liftOK_sound {R : ℕ} {ds : List (ℕ × ℕ × ℕ)} (hok : liftOK R ds = true)
    {d₁ d₂ d₃ d₄ : ℕ × ℕ × ℕ} (h₁ : d₁ ∈ ds) (h₂ : d₂ ∈ ds) (h₃ : d₃ ∈ ds) (h₄ : d₄ ∈ ds)
    (e₁₂ : d₁.1 ≠ d₂.1) (e₂₃ : d₂.1 ≠ d₃.1) (e₃₄ : d₃.1 ≠ d₄.1)
    (l₁₂ : liftLk R d₁.2.2 d₂.2.1 = true) (l₂₃ : liftLk R d₂.2.2 d₃.2.1 = true)
    (l₃₄ : liftLk R d₃.2.2 d₄.2.1 = true)
    (hnd : [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₄.2.2].Nodup) : False := by
  unfold liftOK at hok
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hok d₁ h₁) d₂ h₂
  have hA : (d₁.1 != d₂.1 && liftLk R d₁.2.2 d₂.2.1) = true := by simp [e₁₂, l₁₂]
  rw [hA, Bool.not_true, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 d₃ h₃
  have hB : (d₂.1 != d₃.1 && liftLk R d₂.2.2 d₃.2.1) = true := by simp [e₂₃, l₂₃]
  rw [hB, Bool.not_true, Bool.false_or] at h3
  have h4 := List.all_eq_true.mp h3 d₄ h₄
  have hC : (d₃.1 != d₄.1 && liftLk R d₃.2.2 d₄.2.1 &&
      decide [d₁.2.1, d₂.2.1, d₃.2.1, d₄.2.1, d₄.2.2].Nodup) = true := by
    simp [e₃₄, l₃₄, hnd]
  rw [hC] at h4
  exact absurd h4 (by simp)

/-! ### Soundness -/

/-- **The check decides `NoLongLift`.** -/
theorem noLongLift_of_check {cf : Config} (hcfg : ConfigProg cf.prog)
    (hchk : liftCheck cf = true) :
    (cfmap cf).map.NoLongLift (cfring cf) (cfcontract cf) := by
  classical
  -- notation
  change (cpmap cf.prog).map.NoLongLift ((cpmap cf.prog).cpring.reverse)
    (listMask (cfcontractMask cf) (ctrenum cf.prog))
  set cp := cf.prog with hcp
  set G := (cpmap cp).map with hG
  set L := (cpmap cp).cpring ++ cpker cp with hL
  set E := ctrenum cp with hE
  set R := cprsize cp with hR
  have hplain : G.Plain := cpmap_plain hcfg.cubicProg
  have hbridge : G.Bridgeless := cpmap_bridgeless hcfg.cubicProg
  have hsimple : G.Simple L := cpmap_simple hcfg
  have hringlen : (cpmap cp).cpring.length = R := size_ring_cpmap cp
  have hElen : E.length = ctrmsize cp := length_ctrenum cp
  -- face positions
  have hex : ∀ u, ∃ p, ∃ hp : p < L.length, G.CFace u L[p] := by
    intro u
    obtain ⟨y, hy, huy⟩ := cpmap_cover hcfg u
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hy
    exact ⟨p, hp, huy⟩
  have huniq : ∀ u p p' (hp : p < L.length) (hp' : p' < L.length),
      G.CFace u L[p] → G.CFace u L[p'] → p = p' := by
    intro u p p' hp hp' h1 h2
    by_contra hne
    have hpw := List.pairwise_iff_getElem.mp hsimple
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
  -- ring faces have small positions
  have hring : ∀ a, G.Fband (cpmap cp).cpring.reverse a → pos a < R := by
    intro a ⟨z, hz, haz⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hz)
    have hjL : j < L.length := by rw [hL, List.length_append]; omega
    have hLj : L[j] = (cpmap cp).cpring[j] := List.getElem_append_left hj
    rw [hpos_eq a j hjL (by rw [hLj]; exact haz)]
    omega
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
  -- consecutive darts lie on different edges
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
  have hlk : ∀ {a b : (cpmap cp).Dart}, G.LiftLink (cpmap cp).cpring.reverse a b →
      liftLk R (pos a) (pos b) = true := by
    intro a b hab
    rcases hab with hab | ⟨ha, hb⟩
    · have : pos a = pos b := hpos_eq a (pos b) (hpos b) (hab.trans (hposf b))
      simp [liftLk, this]
    · simp [liftLk, hring a ha, hring b hb]
  refine liftOK_sound hchk hd₁ hd₂ hd₃ hd₄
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

module

public import RP.Regions
public import RP.Extend

@[expose] public section

/-!
# Maps with finitely many regions

`colorFn_finite`: from `FourColorStatement`, every simple map with finitely many regions has
a color function (constant on regions, different on adjacent regions).

Construction, for a fine enough box scale `K`, pixel scale `N` and pixel box `M`:
* each adjacent pair of regions `a < b` has a non-corner border point `pt a b` and a small
  square `box a b` round it, which meets no other region; boxes of different pairs are
  disjoint; `α a b ∈ R a` and `β a b ∈ R b` are points in the box;
* class `W a`: pixels inside region `a` joined to the pixel of its base point `f a` by a walk
  of such pixels; a walk reaches the pixels of `α a b` (rectangle chains, `walk_of_reach`);
* in each box, a staircase from the pixel of `α a b` to that of `β a b`; the free pixels on it
  before the first `b`-pixel join class `a` (`extend_walk`), so some `a`-pixel touches a
  `b`-pixel;
* every other pixel is a class by itself. `grid_coloring_Z` colors the classes.
-/

namespace RP

open Classical

theorem exists_bound2 {P : ℕ → ℕ → ℕ → Prop} (n : ℕ)
    (h : ∀ a < n, ∀ b < n, ∃ N0, ∀ N ≥ N0, P a b N) : ∃ N0, ∀ N ≥ N0, ∀ a < n, ∀ b < n, P a b N :=
  exists_bound n fun a ha => exists_bound n fun b hb => h a ha b hb

theorem exists_bound3 {P : ℕ → ℕ → ℕ → ℕ → Prop} (n : ℕ)
    (h : ∀ a < n, ∀ b < n, ∀ c < n, ∃ N0, ∀ N ≥ N0, P a b c N) :
    ∃ N0, ∀ N ≥ N0, ∀ a < n, ∀ b < n, ∀ c < n, P a b c N :=
  exists_bound n fun a ha => exists_bound2 n fun b hb c hc => h a ha b hb c hc

theorem exists_bound4 {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} (n : ℕ)
    (h : ∀ a < n, ∀ b < n, ∀ c < n, ∀ d < n, ∃ N0, ∀ N ≥ N0, P a b c d N) :
    ∃ N0, ∀ N ≥ N0, ∀ a < n, ∀ b < n, ∀ c < n, ∀ d < n, P a b c d N :=
  exists_bound n fun a ha => exists_bound3 n fun b hb c hc d hd => h a ha b hb c hc d hd

theorem pwalk_end {S : ℤ × ℤ → Prop} {P Q : ℤ × ℤ} (w : PWalk S P Q) (hP : S P) : S Q := by
  induction w with
  | refl => exact hP
  | tail _ hst _ => exact hst.2.2

/-- Every pixel of a walk is reached by the walk. -/
theorem pwalk_reach {S : ℤ × ℤ → Prop} {P Q : ℤ × ℤ} (w : PWalk S P Q) (hP : S P) :
    PWalk (fun R => S R ∧ PWalk S P R) P Q := by
  induction w with
  | refl => exact Relation.ReflTransGen.refl
  | @tail B C wb hst ih =>
    exact ih.tail ⟨hst.1, ⟨pwalk_end wb hP, wb⟩, hst.2.2, wb.tail hst⟩

/-- A point of the closed square of a pixel (its lower left corner). -/
theorem sq_corner {N : ℕ} (hN : 0 < N) (P : ℤ × ℤ) : Sq N P ((P.1 : ℝ) / N, (P.2 : ℝ) / N) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Sq]
  rw [mul_div_cancel₀ _ hN', mul_div_cancel₀ _ hN']
  exact ⟨le_rfl, by linarith, le_rfl, by linarith⟩

/-- **Finite maps.** -/
theorem colorFn_finite (h4 : FCT.FourColorStatement) (m : PMap) (hfs : FiniteSimpleMap m) :
    ∃ c, ColorFn m c := by
  obtain ⟨hs, n, f, hf⟩ := hfs
  have hm := hs.simple_map_plain
  set R : ℕ → Region := fun a => m (f a) with hRdef
  have pair_lt : ∀ {a b}, PairOK m n f a b → a < n ∧ b < n := fun h =>
    ⟨canon_lt hf h.1, canon_lt hf h.2.1⟩
  -- the box scale
  obtain ⟨K1, hK1⟩ : ∃ K1, ∀ K ≥ K1, ∀ a < n, ∀ b < n, ∀ k < n, PairOK m n f a b →
      Canon m n f k → k ≠ a → k ≠ b → ∀ y, inRectangle (sqr (pt m n f a b) K) y → ¬ R k y := by
    apply exists_bound3
    intro a _ b _ k _
    by_cases h : PairOK m n f a b ∧ Canon m n f k ∧ k ≠ a ∧ k ≠ b
    · obtain ⟨N0, hN0⟩ := sqr_avoid (pt_avoid hm h.1 h.2.1 h.2.2.1 h.2.2.2)
      exact ⟨N0, fun N hN _ _ _ _ => hN0 N hN⟩
    · exact ⟨0, fun N _ h1 h2 h3 h5 => absurd ⟨h1, h2, h3, h5⟩ h⟩
  obtain ⟨K2, hK2⟩ : ∃ K2, ∀ K ≥ K2, ∀ a < n, ∀ b < n, ∀ a' < n, ∀ b' < n, PairOK m n f a b →
      PairOK m n f a' b' → ¬ (a = a' ∧ b = b') → ∀ y, inRectangle (sqr (pt m n f a b) K) y →
        ¬ inRectangle (sqr (pt m n f a' b') K) y := by
    apply exists_bound4
    intro a _ b _ a' _ b' _
    by_cases h : PairOK m n f a b ∧ PairOK m n f a' b' ∧ ¬ (a = a' ∧ b = b')
    · obtain ⟨N0, hN0⟩ := sqr_disjoint (pt_ne hm h.1 h.2.1 h.2.2)
      exact ⟨N0, fun N hN _ _ _ => hN0 N hN⟩
    · exact ⟨0, fun N _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  set K := max K1 K2
  let box : ℕ → ℕ → Rectangle := fun a b => sqr (pt m n f a b) K
  have box_avoid : ∀ {a b k}, PairOK m n f a b → Canon m n f k → k ≠ a → k ≠ b →
      ∀ y, inRectangle (box a b) y → ¬ R k y := fun h hk h1 h2 =>
    hK1 K (le_max_left _ _) _ (pair_lt h).1 _ (pair_lt h).2 _ (canon_lt hf hk) h hk h1 h2
  have box_disj : ∀ {a b a' b'}, PairOK m n f a b → PairOK m n f a' b' → ¬ (a = a' ∧ b = b') →
      ∀ y, inRectangle (box a b) y → ¬ inRectangle (box a' b') y := fun h h' hne =>
    hK2 K (le_max_right _ _) _ (pair_lt h).1 _ (pair_lt h).2 _ (pair_lt h').1 _ (pair_lt h').2
      h h' hne
  -- points of the two regions in each box
  have hαβ : ∀ a b, PairOK m n f a b → ∃ q : Point × Point, R a q.1 ∧ inRectangle (box a b) q.1 ∧
      R b q.2 ∧ inRectangle (box a b) q.2 := by
    intro a b h
    obtain ⟨-, ca, cb⟩ := pt_spec h
    obtain ⟨x, hx1, hx2⟩ := ca _ (open_rect (box a b)) (mem_sqr _ _)
    obtain ⟨y, hy1, hy2⟩ := cb _ (open_rect (box a b)) (mem_sqr _ _)
    exact ⟨(x, y), hx1, hx2, hy1, hy2⟩
  choose! q hq using hαβ
  -- the pixel scale
  have reachR : ∀ a, cover m (f a) → ∀ y, R a y → Reach (R a) (f a) y := fun a ha y hy =>
    reach_of_connected (hs.simple_map_open _) (hs.simple_map_connected _) ha hy
  obtain ⟨N, hN⟩ : ∃ N, 0 < N ∧ ∀ a < n, ∀ b < n, PairOK m n f a b →
      PWalk (Inside N (R a)) (pix N (f a)) (pix N (q a b).1) ∧
      PWalk (Inside N (R b)) (pix N (f b)) (pix N (q a b).2) ∧
      Inside N (R a) (pix N (f a)) ∧ Inside N (R b) (pix N (f b)) ∧
      Inside N (R a) (pix N (q a b).1) ∧ Inside N (R b) (pix N (q a b).2) ∧
      IR N (box a b) (pix N (q a b).1) ∧ IR N (box a b) (pix N (q a b).2) := by
    obtain ⟨N0, hN0⟩ : ∃ N0, ∀ N ≥ N0, ∀ a < n, ∀ b < n, 0 < N ∧ (PairOK m n f a b →
        PWalk (Inside N (R a)) (pix N (f a)) (pix N (q a b).1) ∧
        PWalk (Inside N (R b)) (pix N (f b)) (pix N (q a b).2) ∧
        Inside N (R a) (pix N (f a)) ∧ Inside N (R b) (pix N (f b)) ∧
        Inside N (R a) (pix N (q a b).1) ∧ Inside N (R b) (pix N (q a b).2) ∧
        IR N (box a b) (pix N (q a b).1) ∧ IR N (box a b) (pix N (q a b).2)) := by
      apply exists_bound2
      intro a _ b _
      by_cases h : PairOK m n f a b
      · obtain ⟨qa, qab, qb, qbb⟩ := hq a b h
        have ha := h.1.1
        have hb := h.2.1.1
        obtain ⟨A1, -, hA1⟩ := walk_of_reach (reachR a ha _ qa)
        obtain ⟨A2, -, hA2⟩ := walk_of_reach (reachR b hb _ qb)
        obtain ⟨A3, -, hA3⟩ := inside_open (hs.simple_map_open (f a)) ha
        obtain ⟨A4, -, hA4⟩ := inside_open (hs.simple_map_open (f b)) hb
        obtain ⟨A5, -, hA5⟩ := inside_open (hs.simple_map_open (f a)) qa
        obtain ⟨A6, -, hA6⟩ := inside_open (hs.simple_map_open (f b)) qb
        obtain ⟨A7, -, hA7⟩ := inside_rect qab
        obtain ⟨A8, -, hA8⟩ := inside_rect qbb
        refine ⟨max 1 (max (max (max A1 A2) (max A3 A4)) (max (max A5 A6) (max A7 A8))),
          fun N hN' => ⟨by omega, fun _ => ⟨hA1 N (by omega), hA2 N (by omega), hA3 N (by omega),
          hA4 N (by omega), hA5 N (by omega), hA6 N (by omega),
          IR_of_inside (by omega) (hA7 N (by omega)), IR_of_inside (by omega) (hA8 N (by omega))⟩⟩⟩
      · exact ⟨1, fun N hN' => ⟨by omega, fun h' => absurd h' h⟩⟩
    refine ⟨max N0 1, ?_, fun a ha b hb h => (hN0 _ (le_max_left _ _) a ha b hb).2 h⟩
    by_cases hn : 0 < n
    · exact (hN0 _ (le_max_left _ _) 0 hn 0 hn).1
    · omega
  obtain ⟨hNpos, hNw⟩ := hN
  -- the pixel box
  let SB : ℕ → ℕ → ℤ × ℤ → Prop := fun a b P => IR N (box a b) P
  obtain ⟨M, hM⟩ : ∃ M, ∀ a < n, ∀ b < n, PairOK m n f a b →
      InBox M (pix N (f a)) ∧ PWalk (fun P => Inside N (R a) P ∧ InBox M P) (pix N (f a)) (pix N (q a b).1) ∧
      InBox M (pix N (f b)) ∧ PWalk (fun P => Inside N (R b) P ∧ InBox M P) (pix N (f b)) (pix N (q a b).2) ∧
      InBox M (pix N (q a b).1) ∧ PWalk (fun P => SB a b P ∧ InBox M P) (pix N (q a b).1) (pix N (q a b).2) := by
    obtain ⟨M0, hM0⟩ : ∃ M0, ∀ M ≥ M0, ∀ a < n, ∀ b < n, PairOK m n f a b →
        InBox M (pix N (f a)) ∧ PWalk (fun P => Inside N (R a) P ∧ InBox M P) (pix N (f a)) (pix N (q a b).1) ∧
        InBox M (pix N (f b)) ∧ PWalk (fun P => Inside N (R b) P ∧ InBox M P) (pix N (f b)) (pix N (q a b).2) ∧
        InBox M (pix N (q a b).1) ∧ PWalk (fun P => SB a b P ∧ InBox M P) (pix N (q a b).1) (pix N (q a b).2) := by
      apply exists_bound2
      intro a ha b hb
      by_cases h : PairOK m n f a b
      · obtain ⟨w1, w2, -, -, -, -, i1, i2⟩ := hNw a ha b hb h
        obtain ⟨B1, hB1⟩ := pwalk_box w1
        obtain ⟨B2, hB2⟩ := pwalk_box w2
        obtain ⟨B3, hB3⟩ := pwalk_box (stair i1 i2)
        refine ⟨max (max B1 B2) B3, fun M hM' _ => ⟨(hB1 M (by omega)).1, (hB1 M (by omega)).2,
          (hB2 M (by omega)).1, (hB2 M (by omega)).2, (hB3 M (by omega)).1, (hB3 M (by omega)).2⟩⟩
      · exact ⟨0, fun M _ h' => absurd h' h⟩
    exact ⟨M0, hM0 M0 le_rfl⟩
  -- classes
  let W : ℕ → ℤ × ℤ → Prop := fun a P => Inside N (R a) P ∧ InBox M P ∧
    PWalk (fun Q => Inside N (R a) Q ∧ InBox M Q) (pix N (f a)) P
  let Free : ℤ × ℤ → Prop := fun P => ∀ k, Canon m n f k → ¬ W k P
  have inside_same : ∀ {a b P}, Canon m n f a → Canon m n f b → Inside N (R a) P →
      Inside N (R b) P → a = b := by
    intro a b P ha hb h1 h2
    have y := sq_corner hNpos P
    exact canon_ne hm ha hb (hm.map_trans _ _ (h1 _ y) _ (hm.map_sym _ _ (h2 _ y)))
  have hE : ∀ a b, PairOK m n f a b → ∃ E : ℤ × ℤ → Prop,
      (∀ P, E P → Free P ∧ (SB a b P ∧ InBox M P)) ∧
      (∀ P, E P → ∃ Q, W a Q ∧ PWalk (fun R => W a R ∨ E R) P Q) ∧
      ∃ P Q, (W a P ∨ E P) ∧ W b Q ∧ ZAdj P Q := by
    intro a b h
    obtain ⟨ha, hb, hab, -⟩ := id h
    have hlt := pair_lt h
    obtain ⟨-, -, -, ifb, i1, i2, -, -⟩ := hNw a hlt.1 b hlt.2 h
    obtain ⟨-, w1, bfb, w2, bx, ws⟩ := hM a hlt.1 b hlt.2 h
    refine extend_walk (S := fun P => SB a b P ∧ InBox M P) (A := W a) (B := W b) (F := Free)
      (fun P h1 h2 => ?_) (fun P h1 h2 => h1 b hb h2) (fun P hP => ?_) ws
      ⟨i1, bx, w1⟩ ⟨i2, (pwalk_end w2 ⟨ifb, bfb⟩).2, w2⟩
    · exact absurd (inside_same ha hb h1.1 h2.1) (by omega)
    · by_contra hc
      push Not at hc
      obtain ⟨hna, hnb, hnf⟩ := hc
      simp only [Free, not_forall, not_not] at hnf
      obtain ⟨k, hk, hWk⟩ := hnf
      have hka : k ≠ a := fun e => hna (e ▸ hWk)
      have hkb : k ≠ b := fun e => hnb (e ▸ hWk)
      have y := sq_corner hNpos P
      exact box_avoid h hk hka hkb _ (inside_of_IR hNpos hP.1 _ y) (hWk.1 _ y)
  choose! E hEs using hE
  -- class membership and labels
  let InCls : ℕ → ℤ × ℤ → Prop := fun a P => Canon m n f a ∧
    (W a P ∨ ∃ b, PairOK m n f a b ∧ E a b P)
  have cls_unique : ∀ {a a' P}, InCls a P → InCls a' P → a = a' := by
    intro a a' P h h'
    obtain ⟨ha, h1 | ⟨b, hb, hEP⟩⟩ := h <;> obtain ⟨ha', h1' | ⟨b', hb', hEP'⟩⟩ := h'
    · exact inside_same ha ha' h1.1 h1'.1
    · exact absurd h1 (((hEs a' b' hb').1 P hEP').1 a ha)
    · exact absurd h1' (((hEs a b hb).1 P hEP).1 a' ha')
    · by_contra hne
      have y := sq_corner hNpos P
      have i1 := inside_of_IR hNpos ((hEs a b hb).1 P hEP).2.1 _ y
      have i2 := inside_of_IR hNpos ((hEs a' b' hb').1 P hEP').2.1 _ y
      exact box_disj hb hb' (fun e => hne e.1) _ i1 i2
  let ℓ : ℤ × ℤ → ℕ ⊕ (ℤ × ℤ) := fun P => if h : ∃ a, InCls a P then .inl h.choose else .inr P
  have ℓ_cls : ∀ {a P}, InCls a P → ℓ P = .inl a := by
    intro a P h
    have h' : ∃ a, InCls a P := ⟨a, h⟩
    simp only [ℓ, dite_eq_left h']
    exact congrArg _ (cls_unique h'.choose_spec h)
  have cls_box : ∀ {a P}, InCls a P → InBox M P := by
    intro a P h
    obtain ⟨-, h1 | ⟨b, hb, hEP⟩⟩ := h
    · exact h1.2.1
    · exact ((hEs a b hb).1 P hEP).2.2
  -- every pixel of a class is joined to the base pixel inside the class
  have to_base : ∀ {a P}, InCls a P →
      PWalk (fun R => InCls a R) P (pix N (f a)) := by
    have fromW : ∀ {a P}, Canon m n f a → W a P → PWalk (fun R => InCls a R) P (pix N (f a)) := by
      intro a P ha hW
      obtain ⟨hi, hb, hw⟩ := hW
      -- base pixel is in the class
      have hbase : Inside N (R a) (pix N (f a)) ∧ InBox M (pix N (f a)) := by
        by_cases hw0 : pix N (f a) = P
        · rw [hw0]; exact ⟨hi, hb⟩
        · -- the walk starts with a step, whose first pixel satisfies the predicate
          rcases Relation.ReflTransGen.cases_head hw with h0 | ⟨c, hc, -⟩
          · exact absurd h0 hw0
          · exact hc.2.1
      have := pwalk_reach hw hbase
      refine pwalk_symm (pwalk_mono (fun R hR => ⟨ha, Or.inl ⟨hR.1.1, hR.1.2, hR.2⟩⟩) this)
    intro a P h
    obtain ⟨ha, h1 | ⟨b, hb, hEP⟩⟩ := h
    · exact fromW ha h1
    · obtain ⟨Q, hQ, wq⟩ := (hEs a b hb).2.1 P hEP
      exact (pwalk_mono (fun R hR => ⟨ha, hR.elim Or.inl (fun h => Or.inr ⟨b, hb, h⟩)⟩) wq).trans
        (fromW ha hQ)
  -- color the grid
  obtain ⟨col, hcol⟩ := grid_coloring_Z h4 M ℓ (by
    intro P Q hP hQ hPQ
    by_cases hc : ∃ a, InCls a P
    · obtain ⟨a, ha⟩ := hc
      have hQa : InCls a Q := by
        by_cases hq : ∃ a', InCls a' Q
        · obtain ⟨a', ha'⟩ := hq
          rw [ℓ_cls ha, ℓ_cls ha'] at hPQ
          cases hPQ; exact ha'
        · simp only [ℓ, dite_eq_right hq, ℓ_cls ha] at hPQ
          exact absurd hPQ (by simp)
      have w := (to_base ha).trans (pwalk_symm (to_base hQa))
      refine Relation.ReflTransGen.mono (fun A B hAB => ?_) _ _ w
      exact ⟨hAB.1, cls_box hAB.2.1, cls_box hAB.2.2, by rw [ℓ_cls hAB.2.1, ℓ_cls hAB.2.2]⟩
    · have hP' : ℓ P = .inr P := by simp only [ℓ, dite_eq_right hc]
      by_cases hq : ∃ a', InCls a' Q
      · obtain ⟨a', ha'⟩ := hq
        rw [hP', ℓ_cls ha'] at hPQ; exact absurd hPQ (by simp)
      · have hQ' : ℓ Q = .inr Q := by simp only [ℓ, dite_eq_right hq]
        rw [hP', hQ'] at hPQ
        cases hPQ
        exact Relation.ReflTransGen.refl)
  -- read the color of each region
  refine ⟨fun z => if cover m z then col (.inl (idx m n f z)) else 0, ?_, ?_⟩
  · intro z z' h
    simp only [ite_eq_left (cover_left hm h), ite_eq_left (cover_right hm h), idx_congr hm h]
  · intro z z' h
    obtain ⟨hz, hz'⟩ := adjacent_cover hm h
    simp only [ite_eq_left hz, ite_eq_left hz']
    set a := idx m n f z
    set b := idx m n f z'
    have ca : Canon m n f a := canon_idx hm hf hz
    have cb : Canon m n f b := canon_idx hm hf hz'
    have ma : m (f a) z := (idx_spec hf hz).2
    have mb : m (f b) z' := (idx_spec hf hz').2
    have hadj : Adjacent m (f a) (f b) :=
      adjacent_congr hm (hm.map_sym _ _ ma) (hm.map_sym _ _ mb) h
    have hab : a ≠ b := by
      intro e
      apply h.1
      rw [← e] at mb
      exact hm.map_trans z (f a) (hm.map_sym _ _ ma) z' mb
    have key : ∀ {a b}, PairOK m n f a b → col (.inl a) ≠ col (.inl b) := by
      intro a b hp
      obtain ⟨P, Q, hP, hQ, hPQ⟩ := (hEs a b hp).2.2
      have cP : InCls a P := ⟨hp.1, hP.elim Or.inl (fun h => Or.inr ⟨b, hp, h⟩)⟩
      have cQ : InCls b Q := ⟨hp.2.1, Or.inl hQ⟩
      have := hcol P Q (cls_box cP) (cls_box cQ) hPQ (by
        rw [ℓ_cls cP, ℓ_cls cQ]; simp; exact hp.2.2.1.ne)
      rwa [ℓ_cls cP, ℓ_cls cQ] at this
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact key ⟨ca, cb, hlt, hadj⟩
    · exact fun e => key ⟨cb, ca, hlt, adjacent_symm hm hadj⟩ e.symm

/-- **The real-plane four color theorem from the combinatorial one.** -/
theorem fourColorTheorem_of_fct (h4 : FCT.FourColorStatement) : FourColorTheorem := by
  intro m hs
  obtain ⟨c, hc⟩ := colorFn_of_finite (fun m' hfs => colorFn_finite h4 m' hfs) m hs
  exact colorable_of_fn hs.simple_map_plain hc

end RP

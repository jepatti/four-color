import FourColorGeometry.MW.MWDarts
import FourColorGeometry.F7.F7Near

/-! # Mixed wheels: adjacency rows, near ring pairs, radius two, embeddable, every word -/

namespace FourColor
namespace MW

open _root_.List StromquistPort

variable {mid : List Bool} {last : Bool}

local notation "RWm" k "," x => (List.getD (List.getD (adjRows (mwProg mid last)) k []) x false = true)

theorem cpE_mw (hm : mid ≠ []) : cpE (mwProg mid last) = mwE mid last := by
  unfold cpE; rw [cprsize_mw, cpksize_mw, adjE_mw mid last hm]

theorem rows_iff (hm : mid ≠ []) {k p : ℕ} (hk : k < rq mid last + 1 + (mid.length + 3))
    (hp : p < rq mid last + 1 + (mid.length + 3)) :
    (RWm k, p) ↔ ((p, k) ∈ mwE mid last ∨ (k, p) ∈ mwE mid last) := by
  have hN : cprsize (mwProg mid last) + cpksize (mwProg mid last) = rq mid last + 1 + (mid.length + 3) := by
    rw [cprsize_mw, cpksize_mw]
  unfold adjRows
  rw [hN, getD_map_range, if_pos hk, adjRow_eq _ (RYH_mw mid last), hN, getD_map_range, if_pos hp,
    cpE_mw hm]
  simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left; rw [← h1, ← h2]; exact he
    · right; rw [← h1, ← h2]; exact he
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

theorem rows_str (hm : mid ≠ []) {k p : ℕ} (h : RWm k, p) :
    Str mid last (rq mid last + 1) (mid.length + 2) p k := by
  have hN : cprsize (mwProg mid last) + cpksize (mwProg mid last) = rq mid last + 1 + (mid.length + 3) := by
    rw [cprsize_mw, cpksize_mw]
  have hk : k < rq mid last + 1 + (mid.length + 3) := by
    by_contra hc
    unfold adjRows at h; rw [getD_map_range, if_neg (by omega)] at h; simp at h
  have hp : p < rq mid last + 1 + (mid.length + 3) := by
    by_contra hc
    unfold adjRows at h; rw [getD_map_range, if_pos (by omega), adjRow_eq _ (RYH_mw mid last),
      getD_map_range, if_neg (by omega)] at h
    simp at h
  rcases (rows_iff hm hk hp).mp h with h | h
  · exact mwE_sound hm _ h
  · exact str_symm (mwE_sound hm _ h)

/-! ### Some edges that are there -/

theorem mem_ych (hub R : ℕ) : ∀ j, (hub, R) ∈ ych hub R j ∧
    ∀ k < j, (R + k + 1, hub) ∈ ych hub R j ∧ (R + k + 1, R + k) ∈ ych hub R j
  | 0 => ⟨by simp [ych], fun k hk => absurd hk (by omega)⟩
  | j + 1 => by
    obtain ⟨h0, hk⟩ := mem_ych hub R j
    refine ⟨by simp [ych, h0], fun k hkj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkj with h | rfl
    · simp [ych, (hk k h).1, (hk k h).2]
    · simp [ych]

theorem mem_eMid (R : ℕ) : ∀ (m : List Bool) (q i x : ℕ), q - (m.map pk).sum < x → x ≤ q →
    ∃ t < m.length, (x, R + i + t) ∈ eMid R q i m
  | [], q, i, x, h1, h2 => by simp at h1; omega
  | true :: m, q, i, x, h1, h2 => by
    have e : ((true :: m).map pk).sum = 2 + (m.map pk).sum := by simp [pk]
    rw [e] at h1
    by_cases hx : x = q
    · subst hx; exact ⟨0, by simp, by simp [eMid]⟩
    · by_cases hx1 : x = q - 1
      · subst hx1; exact ⟨0, by simp, by simp [eMid]⟩
      · obtain ⟨t, ht, hmem⟩ := mem_eMid R m (q - 2) (i + 1) x (by omega) (by omega)
        exact ⟨t + 1, by simp; omega, by
          simp only [eMid, mem_append]; right
          rw [show R + i + (t + 1) = R + (i + 1) + t by omega]; exact hmem⟩
  | false :: m, q, i, x, h1, h2 => by
    have e : ((false :: m).map pk).sum = 1 + (m.map pk).sum := by simp [pk]
    rw [e] at h1
    by_cases hx : x = q
    · subst hx; exact ⟨0, by simp, by simp [eMid]⟩
    · obtain ⟨t, ht, hmem⟩ := mem_eMid R m (q - 1) (i + 1) x (by omega) (by omega)
      exact ⟨t + 1, by simp; omega, by
        simp only [eMid, mem_append]; right
        rw [show R + i + (t + 1) = R + (i + 1) + t by omega]; exact hmem⟩

theorem mwE_R {R : ℕ} (hR : R = rq mid last + 1) :
    mwE mid last = [(1, 0), (1, R), (1, 2), (0, R - 1), (0, R + 1), (0, R)] ++ eMid R (R - 1) 1 mid ++
      eLast R (mid.length + 1) last ++ eHub R mid.length := by
  subst hR; rfl

theorem mw_ring_wheel (hm : mid ≠ []) {x : ℕ} (hx : x < rq mid last + 1) :
    ∃ i < mid.length + 2, (x, rq mid last + 1 + i) ∈ mwE mid last := by
  have hrq : rq mid last = 1 + (mid.map pk).sum + pk last := rfl
  have hl1 := length_pos_of_ne_nil hm
  obtain ⟨R, hR⟩ : ∃ R, R = rq mid last + 1 := ⟨_, rfl⟩
  rw [← hR] at hx ⊢
  rw [mwE_R hR]
  simp only [mem_append, mem_cons, not_mem_nil, or_false]
  have hpk : pk last = if last then 2 else 1 := rfl
  by_cases hx2 : 2 + pk last ≤ x
  · obtain ⟨t, ht, hmem⟩ := mem_eMid R mid (R - 1) 1 x (by omega) (by omega)
    exact ⟨1 + t, by omega, by left; left; right; rw [show R + (1 + t) = R + 1 + t by omega]; exact hmem⟩
  · by_cases h0 : x = 0
    · subst h0; exact ⟨0, by omega, by simp⟩
    · by_cases h1 : x = 1
      · subst h1; exact ⟨0, by omega, by simp⟩
      · by_cases h2 : x = 2
        · subst h2
          refine ⟨mid.length + 1, by omega, ?_⟩
          left; right; cases last <;> simp [eLast]
        · have hl : last = true := by
            cases last
            · simp [hpk] at hx2; omega
            · rfl
          subst hl
          have h3 : x = 3 := by simp [hpk] at hx2; omega
          subst h3
          refine ⟨mid.length + 1, by omega, ?_⟩
          left; right; simp [eLast]

theorem mw_hub_wheel (hm : mid ≠ []) {i : ℕ} (hi : i < mid.length + 2) :
    (rq mid last + 1 + i, rq mid last + 1 + (mid.length + 2)) ∈ mwE mid last ∨
      (rq mid last + 1 + (mid.length + 2), rq mid last + 1 + i) ∈ mwE mid last := by
  obtain ⟨R, hR⟩ : ∃ R, R = rq mid last + 1 := ⟨_, rfl⟩
  rw [← hR, mwE_R hR]
  obtain ⟨h0, hk⟩ := mem_ych (R + mid.length + 2) R mid.length
  simp only [mem_append, eHub, mem_cons]
  rw [show R + (mid.length + 2) = R + mid.length + 2 by omega]
  rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ mid.length) ∨ i = mid.length + 1 by omega) with rfl | ⟨h1, h2⟩ | rfl
  · right; right; right; rw [add_zero]; exact h0
  · left; right; right; have := (hk (i - 1) (by omega)).1
    rw [show R + (i - 1) + 1 = R + i by omega] at this; exact this
  · left; right; left; right; left; rw [show R + (mid.length + 1) = R + mid.length + 1 by omega]

theorem mw_ww (hm : mid ≠ []) {i : ℕ} (hi : i + 1 < mid.length + 2) :
    (rq mid last + 1 + i + 1, rq mid last + 1 + i) ∈ mwE mid last := by
  have hl1 := length_pos_of_ne_nil hm
  obtain ⟨R, hR⟩ : ∃ R, R = rq mid last + 1 := ⟨_, rfl⟩
  rw [← hR, mwE_R hR]
  obtain ⟨h0, hk⟩ := mem_ych (R + mid.length + 2) R mid.length
  rcases (show i < mid.length ∨ i = mid.length by omega) with h | rfl
  · simp [eHub, (hk i h).2]
  · simp [eHub]

theorem str_rows (hm : mid ≠ []) {k p : ℕ} (hk : k < rq mid last + 1 + (mid.length + 3))
    (hp : p < rq mid last + 1 + (mid.length + 3))
    (h : (p, k) ∈ mwE mid last ∨ (k, p) ∈ mwE mid last) : RWm k, p :=
  (rows_iff hm hk hp).mpr h

/-! ### Near ring pairs and radius two -/

theorem mw_ring_near (hm : mid ≠ []) (p q : ℕ) (hp : p < rq mid last + 1) (hq : q < rq mid last + 1) :
    ((nearMatrix5 (rq mid last + 1) (rq mid last + 1 + (mid.length + 3))
      (adjRows (mwProg mid last))).getD p []).getD q false = true := by
  set R := rq mid last + 1 with hR
  set N := R + (mid.length + 3)
  unfold nearMatrix5
  rw [getD_map_range, if_pos (by omega), getD_map_range, if_pos (by omega)]
  obtain ⟨i, hi, hpi⟩ := mw_ring_wheel (last := last) hm hp
  obtain ⟨j, hj, hqj⟩ := mw_ring_wheel (last := last) hm hq
  have n2 : ∀ {a b c : Bool}, b = true → (a || b || c) = true := fun h => by simp [h]
  unfold nearPair5 nearPair4
  have hub : R + (mid.length + 2) < N := by omega
  exact n2 (dist4_intro (R + i) (R + (mid.length + 2)) (R + j) (by omega) (by omega) hub (by omega)
    (by omega) (by omega)
    (str_rows hm (by omega) (by omega) (Or.inl hpi))
    (str_rows hm (by omega) (by omega) (Or.symm (mw_hub_wheel (last := last) hm hi)))
    (str_rows hm (by omega) (by omega) (mw_hub_wheel (last := last) hm hj))
    (str_rows hm (by omega) (by omega) (Or.inl hqj)))

theorem mw_lk_eq (hm : mid ≠ []) {h t : ℕ}
    (hl : liftLkA (rq mid last + 1) (nearMatrix5 (rq mid last + 1) (rq mid last + 1 + (mid.length + 3))
      (adjRows (mwProg mid last))) h t = true) : h = t := by
  unfold liftLkA at hl
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  rcases hl with h | ⟨⟨hh, ht⟩, hM⟩
  · exact h
  · rw [mw_ring_near hm h t hh ht] at hM; exact absurd hM (by simp)

theorem cfmask1_mw (hm : mid ≠ []) : cfmask1 (mwProg mid last) (mid.length + 2) =
    ⟨(range (rq mid last + 1)).map (fun p => p == rq mid last + 1 + (mid.length + 2)),
      (range' (rq mid last + 1) (mid.length + 3)).map (fun p => p == rq mid last + 1 + (mid.length + 2))⟩ := by
  rw [cfmask1, cprsize_mw, cpksize_mw]
  congr 1
  · symm; apply eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro b hb
    simp only [mem_map, mem_range] at hb
    obtain ⟨x, hx, rfl⟩ := hb
    simp; omega
  · rw [range'_eq_map_range, map_map]
    apply map_congr_left
    intro x _
    simp only [Function.comp]
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega

/-- **Radius two of the kernel of the mixed wheel, every word.** -/
theorem mw_radius2 (hm : mid ≠ []) : cpradius2 (mwProg mid last) (cpksize (mwProg mid last)) = true := by
  have hl1 := length_pos_of_ne_nil hm
  apply cpradius2_of_index _ (mid.length + 2) _ _ (by rw [cpksize_mw]; omega)
  have hnd : (range (rq mid last + 1) ++ range' (rq mid last + 1) (mid.length + 3)).Nodup := by
    rw [← bandL_mw.range_add_eq]; exact nodup_range
  have hR := cprsize_mw mid last
  have hK := cpksize_mw mid last
  rw [cfmask1_mw hm]
  dsimp only
  rw [cpadj_eq_nbr _ _ _ _ (RYH_mw mid last) hnd (by simp [hR]) (by simp [hK]), adjE_mw mid last hm]
  dsimp only
  set R := rq mid last + 1 with hRdef
  set hub := R + (mid.length + 2) with hhub
  set S1 := nbr (mwE mid last) (fun p => p == hub) with hS1
  set S2 : ℕ → Bool := fun x => decide (R ≤ x) && S1 x with hS2
  have e1 : (range R).map (fun p => p == hub) = (range R).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range] at hx
    have a : (x == hub) = false := by simp; omega
    have b : decide (R ≤ x) = false := by simp; omega
    simp only [hS2, a, b, Bool.false_and]
  have e2 : (range' R (mid.length + 3)).map S1 = (range' R (mid.length + 3)).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range'_1] at hx
    have b : decide (R ≤ x) = true := by simp; omega
    simp only [hS2, b, Bool.true_and]
  rw [e1, e2, cpadj_eq_nbr _ _ _ _ (RYH_mw mid last) hnd (by simp [hR]) (by simp [hK]), adjE_mw mid last hm]
  dsimp only
  rw [all_eq_true]
  intro b hb
  simp only [mem_map, mem_range'_1] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  -- a kernel neighbor `y` of `x` that touches the hub
  have hhubw : ∀ i < mid.length + 2, S2 (R + i) = true := by
    intro i hi
    simp only [hS2, hS1, Bool.and_eq_true, decide_eq_true_eq, nbr, any_eq_true, Bool.or_eq_true,
      beq_iff_eq]
    refine ⟨by omega, ?_⟩
    rcases mw_hub_wheel (last := last) hm hi with h | h
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩
  obtain ⟨y, hy, hxy⟩ : ∃ y < mid.length + 2, (x, R + y) ∈ mwE mid last ∨ (R + y, x) ∈ mwE mid last := by
    rcases (show x = hub ∨ (R ≤ x ∧ x + 1 < hub) ∨ x + 1 = hub by omega) with rfl | ⟨h1, h2⟩ | h
    · exact ⟨0, by omega, by
        rcases mw_hub_wheel (last := last) hm (i := 0) (by omega) with h | h
        · exact Or.inr h
        · exact Or.inl h⟩
    · refine ⟨x - R + 1, by omega, Or.inr ?_⟩
      have := mw_ww (last := last) hm (i := x - R) (by omega)
      rwa [show R + (x - R) + 1 = R + (x - R + 1) by omega, show R + (x - R) = x by omega] at this
    · refine ⟨x - R - 1, by omega, Or.inl ?_⟩
      have := mw_ww (last := last) hm (i := x - R - 1) (by omega)
      rwa [show R + (x - R - 1) + 1 = x by omega] at this
  have hy2 := hhubw y hy
  show nbr (mwE mid last) S2 x = true
  simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases hxy with h | h
  · exact ⟨_, h, Or.inl ⟨rfl, hy2⟩⟩
  · exact ⟨_, h, Or.inr ⟨rfl, hy2⟩⟩

/-- **The mixed wheel is embeddable, every word.** -/
theorem embeddable_mw (hm : mid ≠ []) :
    (cpmap (mwProg mid last)).map.Embeddable (cpmap (mwProg mid last)).cpring.reverse :=
  embeddable_of_ringAr (mw_isConfig mid last hm) (ringAr_mw mid last hm) (mw_radius2 hm)

end MW
end FourColor

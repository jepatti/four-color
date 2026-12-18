import FourColorGeometry.PG.PGAdj
import FourColorGeometry.PG.PGArity
import FourColorGeometry.MW.MWRows

/-! # Pentagon wheel with one gap: adjacency rows, near ring pairs, radius two, embeddable -/

namespace FourColor
namespace PG

open _root_.List StromquistPort MW

local notation "RWp" j "," k "," x => (List.getD (List.getD (adjRows (pgProg j)) k []) x false = true)

theorem cpE_pg (j : ℕ) : cpE (pgProg j) = pgE j := by
  unfold cpE; rw [cprsize_pg, cpksize_pg, adjE_pg]

theorem range_add_pg (j : ℕ) : range (j + 4 + (j + 3)) = range (j + 4) ++ range' (j + 4) (j + 3) := by
  rw [range_add]; simp [range'_eq_map_range, add_comm]

theorem rows_iff (j : ℕ) {k p : ℕ} (hk : k < j + 4 + (j + 3)) (hp : p < j + 4 + (j + 3)) :
    (RWp j, k, p) ↔ ((p, k) ∈ pgE j ∨ (k, p) ∈ pgE j) := by
  have hN : cprsize (pgProg j) + cpksize (pgProg j) = j + 4 + (j + 3) := by rw [cprsize_pg, cpksize_pg]
  unfold adjRows
  rw [hN, getD_map_range, if_pos hk, adjRow_eq _ (RYH_pg j), hN, getD_map_range, if_pos hp, cpE_pg]
  simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left; rw [← h1, ← h2]; exact he
    · right; rw [← h1, ← h2]; exact he
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

theorem rows_s (j : ℕ) {k p : ℕ} (h : RWp j, k, p) : S j p k := by
  have hN : cprsize (pgProg j) + cpksize (pgProg j) = j + 4 + (j + 3) := by rw [cprsize_pg, cpksize_pg]
  have hk : k < j + 4 + (j + 3) := by
    by_contra hc
    unfold adjRows at h; rw [getD_map_range, if_neg (by omega)] at h; simp at h
  have hp : p < j + 4 + (j + 3) := by
    by_contra hc
    unfold adjRows at h; rw [getD_map_range, if_pos (by omega), adjRow_eq _ (RYH_pg j),
      getD_map_range, if_neg (by omega)] at h
    simp at h
  rcases (rows_iff j hk hp).mp h with h | h
  · exact pgE_sound j _ h
  · exact s_symm (pgE_sound j _ h)

theorem s_rows (j : ℕ) {k p : ℕ} (hk : k < j + 4 + (j + 3)) (hp : p < j + 4 + (j + 3))
    (h : (p, k) ∈ pgE j ∨ (k, p) ∈ pgE j) : RWp j, k, p :=
  (rows_iff j hk hp).mpr h

/-! ### Some edges that are there -/

theorem mem_eMidF (R : ℕ) : ∀ (c q i k : ℕ), k < c →
    (q - k, q - k - 1) ∈ eMid R q i (replicate c false) ∧
    (q - k, R + i + k + 1) ∈ eMid R q i (replicate c false) ∧
    (q - k, R + i + k) ∈ eMid R q i (replicate c false)
  | 0, _, _, _, h => absurd h (by omega)
  | c + 1, q, i, k, h => by
    rw [replicate_succ]
    rcases k with _ | k
    · simp [eMid]
    · obtain ⟨a, b, d⟩ := mem_eMidF R c (q - 1) (i + 1) k (by omega)
      simp only [eMid, mem_append]
      refine ⟨Or.inr ?_, Or.inr ?_, Or.inr ?_⟩
      · rwa [show q - (k + 1) = q - 1 - k by omega]
      · rwa [show q - (k + 1) = q - 1 - k by omega, show R + i + (k + 1) + 1 = R + (i + 1) + k + 1 by omega]
      · rwa [show q - (k + 1) = q - 1 - k by omega, show R + i + (k + 1) = R + (i + 1) + k by omega]

theorem mem_ychz (hub R : ℕ) : ∀ i, (R, hub) ∈ ychz hub R i ∧ (R, 2) ∈ ychz hub R i ∧ (hub, 2) ∈ ychz hub R i ∧
    ∀ t < i, (R + t + 1, hub) ∈ ychz hub R i ∧ (R + t + 1, R + t) ∈ ychz hub R i
  | 0 => ⟨by simp [ychz], by simp [ychz], by simp [ychz], fun t ht => absurd ht (by omega)⟩
  | i + 1 => by
    obtain ⟨a, b, c, d⟩ := mem_ychz hub R i
    refine ⟨by simp [ychz, a], by simp [ychz, b], by simp [ychz, c], fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | rfl
    · simp [ychz, (d t h).1, (d t h).2]
    · simp [ychz]

theorem pgE_eq (j : ℕ) : pgE j = [(1, 0), (1, j + 4), (1, 2), (0, j + 4 - 1), (0, j + 4 + 1), (0, j + 4)] ++
    eMid (j + 4) (j + 4 - 1) 1 (replicate j false) ++ pTail (j + 4) j := rfl

/-- ring names `4 … R-1`: the ring edge down, and the two wheel faces -/
theorem pg_mid_edges (j : ℕ) {x : ℕ} (h4 : 4 ≤ x) (hx : x < j + 4) :
    (x, x - 1) ∈ pgE j ∧ (x, j + 4 + (j + 5 - x)) ∈ pgE j ∧ (x, j + 4 + (j + 4 - x)) ∈ pgE j := by
  obtain ⟨a, b, c⟩ := mem_eMidF (j + 4) j (j + 4 - 1) 1 (j + 3 - x) (by omega)
  rw [show j + 4 - 1 - (j + 3 - x) = x by omega] at a b c
  rw [pgE_eq]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mem_append]
  · left; right; exact a
  · left; right; rwa [show j + 4 + 1 + (j + 3 - x) + 1 = j + 4 + (j + 5 - x) by omega] at b
  · left; right; rwa [show j + 4 + 1 + (j + 3 - x) = j + 4 + (j + 4 - x) by omega] at c

theorem pg_hub_wheel (j : ℕ) {i : ℕ} (hi : i < j + 2) : (j + 4 + i, j + 4 + (j + 2)) ∈ pgE j := by
  obtain ⟨a, -, -, d⟩ := mem_ychz (j + 4 + j + 2) (j + 4) j
  rw [pgE_eq]; simp only [mem_append, pTail, mem_cons]
  right
  rw [show j + 4 + (j + 2) = j + 4 + j + 2 by omega]
  rcases (show i = 0 ∨ (1 ≤ i ∧ i ≤ j) ∨ i = j + 1 by omega) with rfl | ⟨h1, h2⟩ | rfl
  · right; rw [add_zero]; exact a
  · right; have := (d (i - 1) (by omega)).1
    rwa [show j + 4 + (i - 1) + 1 = j + 4 + i by omega] at this
  · left; simp; omega

theorem pg_ww (j : ℕ) {i : ℕ} (hi : i + 1 < j + 2) : (j + 4 + i + 1, j + 4 + i) ∈ pgE j := by
  obtain ⟨-, -, -, d⟩ := mem_ychz (j + 4 + j + 2) (j + 4) j
  rw [pgE_eq]; simp only [mem_append, pTail, mem_cons]
  right
  rcases (show i < j ∨ i = j by omega) with h | rfl
  · right; exact (d i h).2
  · left; simp

theorem pg_hub_z (j : ℕ) : (j + 4 + (j + 2), 2) ∈ pgE j := by
  obtain ⟨-, -, c, -⟩ := mem_ychz (j + 4 + j + 2) (j + 4) j
  rw [pgE_eq]; simp only [mem_append, pTail, mem_cons]
  right; right; rwa [show j + 4 + (j + 2) = j + 4 + j + 2 by omega]

theorem pg_ring_wheel (j : ℕ) {x : ℕ} (hx : x < j + 4) :
    ∃ i < j + 2, (x, j + 4 + i) ∈ pgE j ∨ (j + 4 + i, x) ∈ pgE j := by
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ 4 ≤ x by omega) with rfl | rfl | rfl | rfl | h4
  · exact ⟨0, by omega, Or.inl (by simp [pgE_eq])⟩
  · exact ⟨0, by omega, Or.inl (by simp [pgE_eq])⟩
  · obtain ⟨-, b, -, -⟩ := mem_ychz (j + 4 + j + 2) (j + 4) j
    exact ⟨0, by omega, Or.inr (by rw [pgE_eq]; simp only [mem_append, pTail, mem_cons]; right; right; simpa using b)⟩
  · exact ⟨j + 1, by omega, Or.inl (by rw [pgE_eq]; simp [pTail]; omega)⟩
  · exact ⟨j + 4 - x, by omega, Or.inl (pg_mid_edges j h4 hx).2.2⟩

/-! ### Near ring pairs and radius two -/

theorem pg_ring_near (j p q : ℕ) (hp : p < j + 4) (hq : q < j + 4) :
    ((nearMatrix5 (j + 4) (j + 4 + (j + 3)) (adjRows (pgProg j))).getD p []).getD q false = true := by
  unfold nearMatrix5
  rw [getD_map_range, if_pos (by omega), getD_map_range, if_pos (by omega)]
  obtain ⟨i, hi, hpi⟩ := pg_ring_wheel j hp
  obtain ⟨i', hi', hqj⟩ := pg_ring_wheel j hq
  have n2 : ∀ {a b c : Bool}, b = true → (a || b || c) = true := fun h => by simp [h]
  unfold nearPair5 nearPair4
  exact n2 (dist4_intro (j + 4 + i) (j + 4 + (j + 2)) (j + 4 + i') (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (s_rows j (by omega) (by omega) hpi)
    (s_rows j (by omega) (by omega) (Or.inr (pg_hub_wheel j hi)))
    (s_rows j (by omega) (by omega) (Or.inl (pg_hub_wheel j hi')))
    (s_rows j (by omega) (by omega) hqj))

theorem pg_lk_eq (j : ℕ) {h t : ℕ}
    (hl : liftLkA (j + 4) (nearMatrix5 (j + 4) (j + 4 + (j + 3)) (adjRows (pgProg j))) h t = true) : h = t := by
  unfold liftLkA at hl
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  rcases hl with h | ⟨⟨hh, ht⟩, hM⟩
  · exact h
  · rw [pg_ring_near j h t hh ht] at hM; exact absurd hM (by simp)

theorem cfmask1_pg (j : ℕ) : cfmask1 (pgProg j) (j + 2) =
    ⟨(range (j + 4)).map (fun p => p == j + 4 + (j + 2)),
      (range' (j + 4) (j + 3)).map (fun p => p == j + 4 + (j + 2))⟩ := by
  rw [cfmask1, cprsize_pg, cpksize_pg]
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

/-- **Radius two of the kernel of the gap configuration.** -/
theorem pg_radius2 (j : ℕ) : cpradius2 (pgProg j) (cpksize (pgProg j)) = true := by
  apply cpradius2_of_index _ (j + 2) _ _ (by rw [cpksize_pg]; omega)
  have hnd : (range (j + 4) ++ range' (j + 4) (j + 3)).Nodup := by
    rw [← range_add_pg]; exact nodup_range
  have hR := cprsize_pg j
  have hK := cpksize_pg j
  rw [cfmask1_pg]
  dsimp only
  rw [cpadj_eq_nbr _ _ _ _ (RYH_pg j) hnd (by simp [hR]) (by simp [hK]), pg_radius2.aux j]
  dsimp only
  set R := j + 4 with hRdef
  set hub := R + (j + 2) with hhub
  set S1 := nbr (pgE j) (fun p => p == hub) with hS1
  set S2 : ℕ → Bool := fun x => decide (R ≤ x) && S1 x with hS2
  have e1 : (range R).map (fun p => p == hub) = (range R).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range] at hx
    have a : (x == hub) = false := by simp; omega
    have b : decide (R ≤ x) = false := by simp; omega
    simp only [hS2, a, b, Bool.false_and]
  have e2 : (range' R (j + 3)).map S1 = (range' R (j + 3)).map S2 := by
    apply map_congr_left
    intro x hx
    rw [mem_range'_1] at hx
    have b : decide (R ≤ x) = true := by simp; omega
    simp only [hS2, b, Bool.true_and]
  rw [e1, e2, cpadj_eq_nbr _ _ _ _ (RYH_pg j) hnd (by simp [hR]) (by simp [hK]), pg_radius2.aux j]
  dsimp only
  rw [all_eq_true]
  intro b hb
  simp only [mem_map, mem_range'_1] at hb
  obtain ⟨x, hx, rfl⟩ := hb
  have hhubw : ∀ i < j + 2, S2 (R + i) = true := by
    intro i hi
    simp only [hS2, hS1, Bool.and_eq_true, decide_eq_true_eq, nbr, any_eq_true, Bool.or_eq_true,
      beq_iff_eq]
    exact ⟨by omega, _, pg_hub_wheel j hi, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨y, hy, hxy⟩ : ∃ y < j + 2, (x, R + y) ∈ pgE j ∨ (R + y, x) ∈ pgE j := by
    rcases (show x = hub ∨ (R ≤ x ∧ x + 1 < hub) ∨ x + 1 = hub by omega) with rfl | ⟨h1, h2⟩ | h
    · exact ⟨0, by omega, Or.inr (pg_hub_wheel j (i := 0) (by omega))⟩
    · refine ⟨x - R + 1, by omega, Or.inr ?_⟩
      have := pg_ww j (i := x - R) (by omega)
      rwa [show R + (x - R) + 1 = R + (x - R + 1) by omega, show R + (x - R) = x by omega] at this
    · refine ⟨x - R - 1, by omega, Or.inl ?_⟩
      have := pg_ww j (i := x - R - 1) (by omega)
      rwa [show R + (x - R - 1) + 1 = x by omega] at this
  have hy2 := hhubw y hy
  show nbr (pgE j) S2 x = true
  simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  rcases hxy with h | h
  · exact ⟨_, h, Or.inl ⟨rfl, hy2⟩⟩
  · exact ⟨_, h, Or.inr ⟨rfl, hy2⟩⟩
where
  aux (j : ℕ) : adjE (pgProg j) (range (j + 4)) (range' (j + 4) (j + 3)) = pgE j := adjE_pg j

/-- **The gap configuration is embeddable.** -/
theorem embeddable_pg (j : ℕ) :
    (cpmap (pgProg j)).map.Embeddable (cpmap (pgProg j)).cpring.reverse :=
  embeddable_of_ringAr (pg_isConfig j) (ringAr_pg j) (pg_radius2 j)

end PG
end FourColor

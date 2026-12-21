import FourColor.Genred.Fan.FanNoLift
import FourColor.Genred.Fan.FaceColor
import FourColor.Lean632.FanCore

/-! # The coloring link: the odd fan's coclosure from `fan_core`, every odd n -/

namespace FourColor

open _root_.List Hypermap

/-! ### Traces and zero-free Kempe closure -/

theorem pairmap_range' (φ : ℕ → Color) : ∀ n s,
    pairmap (· + ·) (φ s) ((range' (s + 1) n).map φ) = (range' s n).map fun i => φ i + φ (i + 1)
  | 0, s => rfl
  | n + 1, s => by
    simp only [range'_succ, map_cons, pairmap]
    rw [pairmap_range' φ n (s + 1)]

theorem sum_telescope (φ : ℕ → Color) : ∀ n s,
    ((range' s n).map fun i => φ i + φ (i + 1)).sum = φ s + φ (s + n)
  | 0, s => by simp
  | n + 1, s => by
    rw [range'_succ, map_cons, sum_cons, sum_telescope φ n (s + 1),
      show s + 1 + n = s + (n + 1) by omega]
    rw [add_assoc, ← add_assoc (φ (s + 1)), Color.add_self, zero_add]

/-- The trace of the ring coloring `φ 0, .., φ (R-1)` (with `φ R = φ 0`). -/
theorem trace_range (φ : ℕ → Color) (R : ℕ) (hR : 1 ≤ R) (hw : φ R = φ 0) :
    trace ((range R).map φ) = (range R).map fun i => φ i + φ (i + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := ⟨R - 1, by omega⟩
  have hl : (range (n + 1)).map φ = φ 0 :: (range' (0 + 1) n).map φ := by
    simp [range_eq_range', range'_succ]
  rw [hl, trace, partialTrace, pairmap_range', completeTrace, sum_telescope, range_succ, map_append,
    range_eq_range', zero_add]
  simp [hw, add_comm]

theorem not_zero_of_matchg : ∀ (lb : List Bool) (et : List Color) (w : Chromogram),
    matchg lb et w = true → (0 : Color) ∉ et
  | lb, [], [], _ => by simp
  | lb, e :: et, s :: w, h => by
    rw [matchg_cons] at h
    cases hm : matchStep e s lb with
    | none => rw [hm] at h; simp at h
    | some lb' =>
      rw [hm] at h
      have := not_zero_of_matchg lb' et w h
      have he : e ≠ 0 := by
        rintro rfl; cases s <;> simp [matchStep] at hm
      simp only [mem_cons, not_or]; exact ⟨Ne.symm he, this⟩
  | _, [], _ :: _, h => by simp [matchg] at h
  | _, _ :: _, [], h => by simp [matchg] at h

theorem kempeClosed_zf {P : List Color → Prop} (hP : KempeClosed P) :
    KempeClosed (fun et => P et ∧ (0 : Color) ∉ et) := by
  intro et ⟨hp, hz⟩
  obtain ⟨hperm, w, hm, hw⟩ := hP et hp
  refine ⟨fun g => ⟨hperm g, ?_⟩, w, hm, fun et' h' => ⟨hw et' h', not_zero_of_matchg _ _ _ h'⟩⟩
  simp only [mem_map, not_exists, not_and]
  intro c hc hgc
  have : c = 0 := by cases g <;> cases c <;> simp_all [EdgePerm.apply] <;> contradiction
  exact hz (this ▸ hc)

/-! ### Fan facts -/

section Fan
variable (U : ℕ)

theorem fan_getD_head (U j : ℕ) (hj : j < 14) :
    (ctrFanE (2 * U + 1)).getD j (0, 0) = (cheadE (2 * U + 1)).getD j (0, 0) := by
  rw [ctrFanE, append_assoc, gD_app_left _ _ _ _ (by rw [show (cheadE _).length = 14 from rfl]; exact hj)]

theorem fan_getD_blk (U t : ℕ) (ht : t ≤ 2 * U + 1) :
    (ctrFanE (2 * U + 1)).getD (14 + (3 * t + 2)) (0, 0) = (4 + t, kf (2 * U + 1) (4 + t)) := by
  have hA : (cheadE (2 * U + 1)).length = 14 := rfl
  have hB := length_cblocksE (2 * U + 1) (2 * U + 1 + 1) 0
  rw [ctrFanE, append_assoc, gD_app_right _ _ _ _ (by rw [hA]; omega), hA,
    show 14 + (3 * t + 2) - 14 = 3 * t + 2 by omega,
    gD_app_left _ _ _ _ (by rw [hB]; omega), getD_cblocksE _ _ 0 t (by omega)]

theorem fan_getD_tl (U t : ℕ) (ht : t ≤ 2 * U + 1) :
    (ctrFanE (2 * U + 1)).getD (14 + 3 * (2 * U + 1 + 1) + (t + 1)) (0, 0) =
      (kf (2 * U + 1) 1, kf (2 * U + 1) (4 + t)) := by
  have hA : (cheadE (2 * U + 1)).length = 14 := rfl
  have hB := length_cblocksE (2 * U + 1) (2 * U + 1 + 1) 0
  rw [ctrFanE, gD_app_right _ _ _ _ (by simp [hA, hB]),
    show (cheadE _ ++ cblocksE _ 0 _).length = 14 + 3 * (2 * U + 1 + 1) by simp [hA, hB],
    show 14 + 3 * (2 * U + 1 + 1) + (t + 1) - (14 + 3 * (2 * U + 1 + 1)) = t + 1 by omega,
    getD_ctailE _ _ ht]

/-- Every spider edge is a selected contract edge. -/
theorem fanCC_of_sp {x y : ℕ} (h : Sp U x y) :
    ∃ i ∈ fanCC U, (ctrFanE (2 * U + 1)).getD i (0, 0) = (x, y) := by
  unfold Sp at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩
  · exact ⟨1, by simp [fanCC], by rw [fan_getD_head U 1 (by omega)]; rfl⟩
  · exact ⟨2, by simp [fanCC], by rw [fan_getD_head U 2 (by omega)]; rfl⟩
  · exact ⟨6, by simp [fanCC], by rw [fan_getD_head U 6 (by omega)]; simp [cheadE]⟩
  · exact ⟨9, by simp [fanCC], by rw [fan_getD_head U 9 (by omega)]; rfl⟩
  · refine ⟨14 + (3 * (2 * j) + 2), ?_, by rw [fan_getD_blk U (2 * j) (by omega)]⟩
    rw [mem_fanCC]
    rcases j with _ | j
    · simp
    · exact Or.inr (Or.inl ⟨j, by omega, by omega⟩)
  · refine ⟨14 + 3 * (2 * U + 1 + 1) + (2 * j + 1), ?_, by rw [fan_getD_tl U (2 * j) (by omega)]⟩
    rw [mem_fanCC]
    rcases j with _ | j
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, by omega⟩))

theorem sp_lt {x y : ℕ} (h : SpS U x y) : x < 2 * (2 * U + 1) + 12 ∧ y < 2 * (2 * U + 1) + 12 := by
  unfold SpS Sp at h; simp only [kf] at h
  rcases h with (h|h|h|h|⟨j,hj,h⟩|⟨j,hj,h⟩) | (h|h|h|h|⟨j,hj,h⟩|⟨j,hj,h⟩) <;> omega

theorem sp_not_ring_ring {x y : ℕ} (hx : x < 2 * U + 8) (hy : y < 2 * U + 8) : ¬ SpS U x y := by
  intro h; unfold SpS Sp at h; simp only [kf] at h
  rcases h with (h|h|h|h|⟨j,hj,h⟩|⟨j,hj,h⟩) | (h|h|h|h|⟨j,hj,h⟩|⟨j,hj,h⟩) <;> omega

theorem bandL_fan {i p : ℕ} (hi : i < 4 * (2 * U + 1) + 19) (hp : p < 2 * (2 * U + 1) + 12) :
    (bandL (fanProg (2 * U + 1 + 6)) i).getD p false = true ↔
      p = ((ctrFanE (2 * U + 1)).getD i (0, 0)).1 ∨ p = ((ctrFanE (2 * U + 1)).getD i (0, 0)).2 := by
  set m := 2 * U + 1
  have hL : ctrmsize (fanProg (m + 6)) = (ctrFanE m).length := by
    rw [length_ctrFanE, show m + 6 = 2 * U + 7 by omega, ctrmsize_fan]; omega
  have hb := ctrband_eq_band (fanProg (m + 6)) (range (m + 7)) (range' (m + 7) (m + 5))
    (singleMask (ctrmsize (fanProg (m + 6))) i) (RYH_fanProg _) (fanProg_isConfig _ (by omega)).2
    (by rw [range_append_range']; exact nodup_range) (by simp [cprsize_fan])
    (by simp [cpksize_fan]) (by rw [length_singleMask])
  rw [ctrE_fan, hL] at hb
  rw [bandL, hL, hb]
  simp only [← map_append, range_append_range']
  rw [getD_map_range, if_pos (by omega), band_single _ _ _ (by rw [length_ctrFanE]; omega)]
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h.symm

theorem fan_adjRow {k p : ℕ} (hk : k < 2 * (2 * U + 1) + 12) (hp : p < 2 * (2 * U + 1) + 12)
    (h : Adj (2 * U + 1) p k) : (adjRow (fanProg (2 * U + 1 + 6)) k).getD p false = true := by
  rw [adjRow_fan, getD_map_range, if_pos hp]; exact h

theorem blocksE_mem3 (m : ℕ) : ∀ i j t, t < i → (3 + j + t, 4 + j + t) ∈ blocksE m j i
  | 0, _, _, h => by omega
  | i + 1, j, 0, _ => by simp [blocksE]
  | i + 1, j, t + 1, h => by
    have h1 := blocksE_mem3 m i (j + 1) t (by omega)
    simp only [blocksE, mem_cons]
    exact Or.inr (Or.inr (Or.inr (by convert h1 using 2 <;> omega)))

/-- Consecutive ring faces are adjacent. -/
theorem ring_adj (m i : ℕ) (hi : i < m + 7) : Adj m i (if i = m + 6 then 0 else i + 1) := by
  by_cases h6 : i = m + 6
  · subst h6; simp only [if_pos rfl]; exact adj_symm (adj_of_mem (by simp [fanE, headE]))
  rw [if_neg h6]
  by_cases h0 : i = 0
  · subst h0; exact adj_symm (adj_of_mem (by simp [fanE, headE]))
  by_cases h1 : i = 1
  · subst h1; exact adj_of_mem (by simp [fanE, headE])
  by_cases h2 : i = 2
  · subst h2; exact adj_of_mem (by simp [fanE, headE])
  by_cases h4 : i = m + 4
  · subst h4; exact adj_symm (adj_of_mem (by simp [fanE, headE]))
  by_cases h5 : i = m + 5
  · subst h5; exact adj_of_mem (by simp [fanE, headE])
  have := blocksE_mem3 m (m + 1) 0 (i - 3) (by omega)
  rw [show 3 + 0 + (i - 3) = i by omega, show 4 + 0 + (i - 3) = i + 1 by omega] at this
  exact adj_of_mem (by simp [fanE, this])

end Fan

/-! ### Contract colorings are compatible -/

theorem mem_fanCC_lt {U i : ℕ} (h : i ∈ fanCC U) : i < 4 * (2 * U + 1) + 19 := by
  rw [mem_fanCC] at h; omega

theorem mask_fanOdd {U i : ℕ} (h : i ∈ fanCC U) :
    (cfcontractMask (cfFanOdd U)).getD i false = true := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  refine ⟨?_, h⟩
  rw [fanOdd_prog, show 2 * U + 1 + 6 = 2 * U + 7 by omega, ctrmsize_fan]
  have := mem_fanCC_lt h; omega

theorem fanCC_of_mask {U i : ℕ} (h : (cfcontractMask (cfFanOdd U)).getD i false = true) :
    i ∈ fanCC U := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add] at h
  exact h.2

/-- **Every contract coloring of the odd fan is a `fan_core`-compatible ring coloring.** -/
theorem fan_cc_compat (U : ℕ) {c : (cpmap (fanProg (2 * U + 1 + 6))).Dart → Color}
    (hc : (cpmap (fanProg (2 * U + 1 + 6))).map.CcColoring
      (listMask (cfcontractMask (cfFanOdd U)) (ctrenum (fanProg (2 * U + 1 + 6)))) c) :
    ∃ φ, Fan.Compat (U + 2) φ ∧
      trace ((cpmap (fanProg (2 * U + 1 + 6))).cpring.map c) = Fan.fanTrace (U + 2) φ := by
  classical
  have hcfg : ConfigProg (fanProg (2 * U + 1 + 6)) := fanProg_isConfig _ (by omega)
  have hN : cprsize (fanProg (2 * U + 1 + 6)) + cpksize (fanProg (2 * U + 1 + 6)) = 2 * (2 * U + 1) + 12 := by rw [cprsize_fan, cpksize_fan]; omega
  have hLl : ((cpmap (fanProg (2 * U + 1 + 6))).cpring ++ cpker (fanProg (2 * U + 1 + 6))).length = 2 * (2 * U + 1) + 12 := by rw [length_L hcfg, hN]
  have hctr : ctrmsize (fanProg (2 * U + 1 + 6)) = 4 * (2 * U + 1) + 19 := by
    rw [show 2 * U + 1 + 6 = 2 * U + 7 by omega, ctrmsize_fan]; omega
  let g : ℕ → Color := fun p => if h : p < 2 * (2 * U + 1) + 12 then
    c (((cpmap (fanProg (2 * U + 1 + 6))).cpring ++ cpker (fanProg (2 * U + 1 + 6)))[p]'(by rw [hLl]; exact h)) else 0
  have hg : ∀ p (hp : p < ((cpmap (fanProg (2 * U + 1 + 6))).cpring ++ cpker (fanProg (2 * U + 1 + 6))).length),
      c ((cpmap (fanProg (2 * U + 1 + 6))).cpring ++ cpker (fanProg (2 * U + 1 + 6)))[p] = g p := by
    intro p hp; simp only [g, dif_pos (show p < 2 * (2 * U + 1) + 12 by omega)]
  -- equal across spider edges
  have hA : ∀ x y, Sp U x y → g x = g y := by
    intro x y hxy
    obtain ⟨i, hi, he⟩ := fanCC_of_sp U hxy
    have hil := mem_fanCC_lt hi
    obtain ⟨a, b, ha, hb, hab, ba, bb, hcab⟩ :=
      ccColoring_band hcfg hc (by rw [hctr]; exact hil) (mask_fanOdd hi)
    rw [hg a ha, hg b hb] at hcab
    have ea := (bandL_fan U hil (by omega)).mp ba
    have eb := (bandL_fan U hil (by omega)).mp bb
    rw [he] at ea eb
    simp only at ea eb
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
    · exact absurd rfl hab
    · exact hcab
    · exact hcab.symm
    · exact absurd rfl hab
  -- equal adjacent faces are spider-joined
  have hB : ∀ k p, k < 2 * (2 * U + 1) + 12 → p < 2 * (2 * U + 1) + 12 → k ≠ p → Adj (2 * U + 1) p k → g k = g p → SpS U k p := by
    intro k p hk hp hkp hadj heq
    have hk' : k < cprsize (fanProg (2 * U + 1 + 6)) + cpksize (fanProg (2 * U + 1 + 6)) := by omega
    have hp' : p < cprsize (fanProg (2 * U + 1 + 6)) + cpksize (fanProg (2 * U + 1 + 6)) := by omega
    obtain ⟨i, hi, hbit, bk, bp⟩ := ccColoring_link hcfg hc hk' hp' (fan_adjRow U hk hp hadj)
      (by rw [hg k (by omega), hg p (by omega)]; exact heq)
    have hiC := fanCC_of_mask hbit
    have hil := mem_fanCC_lt hiC
    have ek := (bandL_fan U hil hk).mp bk
    have ep := (bandL_fan U hil hp).mp bp
    have hs := sp_of_fanCC hiC
    rcases ek with rfl | rfl <;> rcases ep with rfl | rfl
    · exact absurd rfl hkp
    · exact Or.inl hs
    · exact Or.inr hs
    · exact absurd rfl hkp
  -- the model coloring
  let φ : ℕ → Color := fun i => if i < (2 * U + 1) + 7 then g i else g 0
  have hφ : ∀ i, i < (2 * U + 1) + 7 → φ i = g i := fun i hi => by simp [φ, hi]
  have hub4 : g 4 = g (kf (2 * U + 1) 1) := by
    rw [hA 4 (kf (2 * U + 1) 4) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨0, by omega, rfl, rfl⟩)))))]
    exact (hA (kf (2 * U + 1) 1) (kf (2 * U + 1) 4) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨0, by omega, rfl, rfl⟩)))))).symm
  refine ⟨φ, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show φ (2 * (U + 2) + 4) = φ 0
    simp [φ, show ¬ (2 * (U + 2) + 4 < (2 * U + 1) + 7) by omega]
  · intro i hi
    rw [show 2 * (U + 2) + 4 = (2 * U + 1) + 7 by omega] at hi
    have hadj := ring_adj (2 * U + 1) i hi
    by_cases h6 : i = (2 * U + 1) + 6
    · subst h6
      rw [if_pos rfl] at hadj
      rw [hφ _ hi, show φ ((2 * U + 1) + 6 + 1) = g 0 by simp [φ]]
      intro heq
      exact sp_not_ring_ring U (by omega) (by omega)
        (hB 0 ((2 * U + 1) + 6) (by omega) (by omega) (by omega) hadj heq.symm)
    · rw [if_neg h6] at hadj
      rw [hφ _ hi, hφ _ (by omega)]
      intro heq
      exact sp_not_ring_ring U (by omega) (by omega)
        (hB (i + 1) i (by omega) (by omega) (by omega) hadj heq.symm)
  · rw [hφ 2 (by omega), hφ 0 (by omega), hA 2 (kf (2 * U + 1) 0) (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hA 0 (kf (2 * U + 1) 0) (Or.inl ⟨rfl, rfl⟩)]
  · intro t ht
    rw [hφ _ (by omega), hφ 4 (by omega), hub4]
    by_cases hU : t ≤ U
    · rw [hA (2 * t + 4) (kf (2 * U + 1) (4 + 2 * t))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, hU, by omega, rfl⟩)))))]
      exact (hA (kf (2 * U + 1) 1) (kf (2 * U + 1) (4 + 2 * t))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨t, hU, rfl, rfl⟩)))))).symm
    · obtain rfl : t = U + 1 := by omega
      rw [hA (2 * (U + 1) + 4) (kf (2 * U + 1) 2) (Or.inr (Or.inr (Or.inl ⟨by omega, rfl⟩))),
        hA (kf (2 * U + 1) 2) (kf (2 * U + 1) 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))]
  · rw [hφ 0 (by omega), hφ 4 (by omega), hub4]
    intro heq
    have hadj : Adj (2 * U + 1) 0 (kf (2 * U + 1) 1) := adj_of_mem (by simp [fanE, headE])
    have := hB (kf (2 * U + 1) 1) 0 (by simp [kf]; omega) (by omega) (by simp [kf]) hadj heq.symm
    exact absurd this (by unfold SpS Sp; simp only [kf]; omega)
  · rw [show 2 * (U + 2) + 3 = (2 * U + 1) + 6 by omega, hφ _ (by omega), hφ 4 (by omega), hub4]
    intro heq
    have hadj : Adj (2 * U + 1) ((2 * U + 1) + 6) (kf (2 * U + 1) 1) := adj_of_mem (by simp [fanE, headE])
    have := hB (kf (2 * U + 1) 1) ((2 * U + 1) + 6) (by simp [kf]; omega) (by omega) (by simp [kf]) hadj heq.symm
    exact absurd this (by unfold SpS Sp; simp only [kf]; omega)
  · have hR : (cpmap (fanProg (2 * U + 1 + 6))).cpring.length = (2 * U + 1) + 7 := by rw [size_ring_cpmap, cprsize_fan]
    have hmap : (cpmap (fanProg (2 * U + 1 + 6))).cpring.map c = (range ((2 * U + 1) + 7)).map φ := by
      apply ext_getElem (by simp [hR])
      intro j h1 h2
      simp only [getElem_map, getElem_range]
      rw [hφ j (by simpa using h2)]
      have hj : j < ((cpmap (fanProg (2 * U + 1 + 6))).cpring ++ cpker (fanProg (2 * U + 1 + 6))).length := by rw [hLl]; simp at h2; omega
      rw [← hg j hj, getElem_append_left]
    rw [hmap, trace_range φ ((2 * U + 1) + 7) (by omega) (by simp [φ]), Fan.fanTrace,
      show 2 * (U + 2) + 4 = (2 * U + 1) + 7 by omega]

/-! ### Extendable ring colorings are ring traces of the fan -/

/-- The face coloring built from a ring coloring `φ`, hub color `c` and fives `v`. -/
def extG (m : ℕ) (φ : ℕ → Color) (c : Color) (v : ℕ → Color) (x : ℕ) : Color :=
  if x < m + 7 then φ x else if x = kf m 0 then v 1 else if x = kf m 1 then c
  else if x = kf m 2 then v (m + 4) else v (x - (m + 7) - 1)

theorem fanE_proper (m : ℕ) (φ : ℕ → Color) (c : Color) (v : ℕ → Color)
    (hw : φ (m + 7) = φ 0) (hp : ∀ i < m + 7, φ i ≠ φ (i + 1))
    (hc0 : c ≠ φ 0) (hc6 : c ≠ φ (m + 6))
    (hv : ∀ i, 1 ≤ i → i ≤ m + 4 → v i ≠ c ∧ v i ≠ φ i ∧ v i ≠ φ (i + 1))
    (hvv : ∀ i, 1 ≤ i → i < m + 4 → v i ≠ v (i + 1))
    (hv1 : v 1 ≠ φ 0) (hvl : v (m + 4) ≠ φ (m + 6)) :
    ∀ e ∈ fanE m, extG m φ c v e.1 ≠ extG m φ c v e.2 := by
  have gR : ∀ x, x < m + 7 → extG m φ c v x = φ x := fun x hx => by simp [extG, hx]
  have g0 : extG m φ c v (kf m 0) = v 1 := by simp [extG, kf]
  have g1 : extG m φ c v (kf m 1) = c := by simp [extG, kf]
  have g2 : extG m φ c v (kf m 2) = v (m + 4) := by simp [extG, kf]
  have gj : ∀ j, 3 ≤ j → extG m φ c v (kf m j) = v (j - 1) := fun j hj => by
    simp only [extG, kf]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    congr 1; omega
  have hw' : φ (m + 6 + 1) = φ 0 := hw
  intro e he
  simp only [fanE, headE, mem_append, mem_cons, not_mem_nil, or_false] at he
  rcases he with ((h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h) | h) | h | h | h <;> try subst h
  · rw [gR 1 (by omega), gR 0 (by omega)]; exact Ne.symm (hp 0 (by omega))
  · rw [gR 1 (by omega), g0]; exact Ne.symm (hv 1 le_rfl (by omega)).2.1
  · rw [gR 1 (by omega), gR 2 (by omega)]; exact hp 1 (by omega)
  · rw [gR 0 (by omega), gR (m + 6) (by omega), ← hw']; exact Ne.symm (hp (m + 6) (by omega))
  · rw [gR 0 (by omega), g1]; exact Ne.symm hc0
  · rw [gR 0 (by omega), g0]; exact Ne.symm hv1
  · rw [gR (m + 5) (by omega), gR (m + 4) (by omega)]; exact Ne.symm (hp (m + 4) (by omega))
  · rw [gR (m + 5) (by omega), g2]; exact Ne.symm (hv (m + 4) (by omega) le_rfl).2.2
  · rw [gR (m + 5) (by omega), gR (m + 6) (by omega)]; exact hp (m + 5) (by omega)
  · rw [gR (m + 6) (by omega), g2]; exact Ne.symm hvl
  · rw [gR (m + 6) (by omega), g1]; exact Ne.symm hc6
  · rw [gR 2 (by omega), g0]; exact Ne.symm (hv 1 le_rfl (by omega)).2.2
  · rw [gR 2 (by omega), gj 3 le_rfl]; exact Ne.symm (hv 2 (by omega) (by omega)).2.1
  · rw [gR 2 (by omega), gR 3 (by omega)]; exact hp 2 (by omega)
  · rw [g0, g1]; exact (hv 1 le_rfl (by omega)).1
  · rw [g0, gj 3 le_rfl]; exact hvv 1 le_rfl (by omega)
  · obtain ⟨t, ht, h1, h2⟩ := mem_blocksE m _ _ e h
    rw [h1]
    rcases h2 with h2 | h2 | h2 <;> rw [h2]
    · rw [gR _ (by omega), gj _ (by omega)]
      have := (hv (2 + t) (by omega) (by omega)).2.2
      convert Ne.symm this using 2 <;> omega
    · rw [gR _ (by omega), gj _ (by omega)]
      have := (hv (3 + t) (by omega) (by omega)).2.1
      convert Ne.symm this using 2 <;> omega
    · rw [gR _ (by omega), gR _ (by omega)]
      convert hp (3 + t) (by omega) using 2 <;> omega
  · rw [gR (m + 4) (by omega), gj (m + 4) (by omega)]
    have := (hv (m + 3) (by omega) (by omega)).2.2
    rw [show m + 4 - 1 = m + 3 by omega]; exact Ne.symm this
  · rw [gR (m + 4) (by omega), g2]; exact Ne.symm (hv (m + 4) (by omega) le_rfl).2.1
  · rcases mem_ychainE _ _ _ _ e h with ⟨t, ht, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, show kf m 3 + t = kf m (3 + t) by simp [kf]; omega, gj _ (by omega), g1,
        show 3 + t - 1 = 2 + t by omega]
      exact (hv (2 + t) (by omega) (by omega)).1
    · rw [h1, h2, show kf m 3 + t = kf m (3 + t) by simp [kf]; omega,
        show kf m (3 + t) + 1 = kf m (4 + t) by simp [kf]; omega, gj _ (by omega), gj _ (by omega),
        show 3 + t - 1 = 2 + t by omega, show 4 + t - 1 = 2 + t + 1 by omega]
      exact hvv _ (by omega) (by omega)
    · rw [h1, h2, show kf m 3 + (m + 1) = kf m (m + 4) by simp [kf]; omega, gj _ (by omega), g2,
        show m + 4 - 1 = m + 3 by omega]
      exact hvv (m + 3) (by omega) (by omega)
    · rw [h1, h2, g1, g2]; exact Ne.symm (hv (m + 4) (by omega) le_rfl).1

theorem fan_rowbit_adj {m k p : ℕ} (hp : p < 2 * m + 12)
    (h : (adjRow (fanProg (m + 6)) k).getD p false = true) : Adj m p k := by
  rw [adjRow_fan, getD_map_range, if_pos hp] at h; exact h

/-- **Extendable, properly ring-colored `fan_core` traces are ring traces of the fan map.** -/
theorem fan_ext_ringTrace (U : ℕ) {φ : ℕ → Color} (hw : φ (2 * U + 8) = φ 0)
    (hp : ∀ i < 2 * U + 8, φ i ≠ φ (i + 1)) (he : Fan.Ext (U + 2) φ) :
    (cpmap (fanProg (2 * U + 1 + 6))).map.RingTrace (cpmap (fanProg (2 * U + 1 + 6))).cpring
      (Fan.fanTrace (U + 2) φ) := by
  have hcfg : ConfigProg (fanProg (2 * U + 1 + 6)) := fanProg_isConfig _ (by omega)
  obtain ⟨c, v, hc0, hc6, hv, hvv, hv1, hvl⟩ := he
  rw [show 2 * (U + 2) + 3 = 2 * U + 1 + 6 by omega] at hc6 hvl
  rw [show 2 * (U + 2) + 1 = 2 * U + 1 + 4 by omega] at hv hvv hvl
  have hP := fanE_proper (2 * U + 1) φ c v (by rw [show 2 * U + 1 + 7 = 2 * U + 8 by omega]; exact hw)
    (fun i hi => hp i (by omega)) hc0 hc6 hv hvv hv1 hvl
  have hN : cprsize (fanProg (2 * U + 1 + 6)) + cpksize (fanProg (2 * U + 1 + 6)) = 2 * (2 * U + 1) + 12 := by
    rw [cprsize_fan, cpksize_fan]; omega
  obtain ⟨k, hk, hkL⟩ := coloring_of_names hcfg (extG (2 * U + 1) φ c v) (by
    intro a b ha hb hab
    have hadj := fan_rowbit_adj (by omega) hab
    obtain ⟨e, he, h⟩ := adj_iff.mp hadj
    have := hP e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at this; exact Ne.symm this
    · rw [h1, h2] at this; exact this)
  refine ⟨k, hk, ?_⟩
  have hR : (cpmap (fanProg (2 * U + 1 + 6))).cpring.length = 2 * U + 8 := by
    rw [size_ring_cpmap, cprsize_fan]
  have hLl := length_L hcfg
  have hmap : (cpmap (fanProg (2 * U + 1 + 6))).cpring.map k = (range (2 * U + 8)).map φ := by
    apply ext_getElem (by simp [hR])
    intro j h1 h2
    simp only [getElem_map, getElem_range]
    simp only [length_map, length_range] at h2
    have hj : j < ((cpmap (fanProg (2 * U + 1 + 6))).cpring ++ cpker (fanProg (2 * U + 1 + 6))).length := by
      rw [hLl, hN]; omega
    have e := hkL j hj
    rw [List.getElem_append_left (by rw [hR]; omega)] at e
    rw [e]
    simp [extG, show j < 2 * U + 1 + 7 by omega]
  rw [hmap, trace_range φ _ (by omega) hw, Fan.fanTrace, show 2 * (U + 2) + 4 = 2 * U + 8 by omega]

/-- **The coclosure condition for the odd fan, every odd hub size `2U + 7`.** -/
theorem fanOdd_coclosure (U : ℕ) : ∀ et : List Color,
    (cfmap (cfFanOdd U)).map.CcRingTrace (cfcontract (cfFanOdd U)) (cfring (cfFanOdd U)).reverse et →
    KempeCoclosure ((cfmap (cfFanOdd U)).map.RingTrace (cfring (cfFanOdd U)).reverse) et := by
  intro et ⟨k, hk, het⟩
  change (cpmap (fanProg (2 * U + 1 + 6))).map.CcColoring
    (listMask (cfcontractMask (cfFanOdd U)) (ctrenum (fanProg (2 * U + 1 + 6)))) k at hk
  change et = trace ((cpmap (fanProg (2 * U + 1 + 6))).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (fanProg (2 * U + 1 + 6))).map.RingTrace
    (cpmap (fanProg (2 * U + 1 + 6))).cpring.reverse.reverse) et
  rw [List.reverse_reverse]
  obtain ⟨φ, hφ, htr⟩ := fan_cc_compat U hk
  have hetφ : et = Fan.fanTrace (U + 2) φ := het.trans htr
  subst hetφ
  intro P hP hPet
  have hzf : (0 : Color) ∉ Fan.fanTrace (U + 2) φ := by
    simp only [Fan.fanTrace, mem_map, mem_range, not_exists, not_and]
    intro i hi h0
    exact hφ.proper i hi (Color.add_eq_zero_iff.mp h0)
  obtain ⟨et', ⟨φ', hw', rfl, hext⟩, hP', hz'⟩ :=
    Fan.fan_core (T := U + 2) (by omega) hφ _ (kempeClosed_zf hP) ⟨hPet, hzf⟩
  refine ⟨_, ?_, hP'⟩
  apply fan_ext_ringTrace U (by rw [show 2 * U + 8 = 2 * (U + 2) + 4 by omega]; exact hw') _ hext
  intro i hi heq
  apply hz'
  simp only [Fan.fanTrace, mem_map, mem_range]
  exact ⟨i, by omega, by rw [heq, Color.add_self]⟩

end FourColor

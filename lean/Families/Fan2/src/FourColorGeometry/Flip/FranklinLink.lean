import FourColorGeometry.Fan.FanColor
import FourColorGeometry.Flip.FranklinCore

/-! # The coloring link for the even fan's full Franklin contract `dc :: cc`, every even n

`cfFanFr W` : hub `n = 2W + 6` (allN index `m = 2W`), contract = Franklin's spider at the hub
(`h = v1 = r0`, `h = v(2i+3) = r(2i+2)`, `h = v_last = r_last`) plus `dc = v(m+3) v(m+4)`.
Every contract coloring has a Franklin-compatible ring coloring (`fr_cc_compat`), which
extends by `franklin_ext`; so the coclosure holds with no Kempe step (`fanFr_coclosure`). -/

namespace FourColor

open _root_.List Hypermap

/-- Franklin's contract plus `dc`, as `ctrFanE` indices. -/
def frCC (W : ℕ) : List ℕ :=
  [0, 5, 6, 9] ++ (range (W + 1)).map (fun i => 14 + 6 * i) ++ [17 + 6 * W] ++
    (range (W + 1)).map (fun t => 18 + 6 * W + 2 * t)

theorem mem_frCC (W x : ℕ) : x ∈ frCC W ↔ (x = 0 ∨ x = 5 ∨ x = 6 ∨ x = 9) ∨
    (∃ i, i < W + 1 ∧ 14 + 6 * i = x) ∨ x = 17 + 6 * W ∨ (∃ t, t < W + 1 ∧ 18 + 6 * W + 2 * t = x) := by
  simp [frCC, or_assoc]

theorem mem_frCC_lt {W i : ℕ} (h : i ∈ frCC W) : i < 4 * (2 * W) + 19 := by
  rw [mem_frCC] at h; omega

/-- The full-contract configuration (prog shared with the sparse sub-contract configs). -/
def cfFanFr (W : ℕ) : Config := ⟨false, frCC W, fanProg (2 * W + 6)⟩

theorem fanFr_prog (W : ℕ) : (cfFanFr W).prog = fanProg (2 * W + 6) := rfl

theorem fr_ctrmsize_fanE (m : ℕ) : ctrmsize (fanProg (m + 6)) = 4 * m + 19 := by
  rw [fanProg_eq]
  simp only [ctrmsize, ctrmsize_R, ctrmsize_blocks, fanRest]
  rw [show m + 2 = (m + 1) + 1 by omega, ctrmsize_Ys]
  omega

/-- The contract edges, as face pairs. -/
def FrSpE (W x y : ℕ) : Prop :=
  (x = 1 ∧ y = kf (2 * W) 0) ∨ (x = kf (2 * W) 0 ∧ y = kf (2 * W) 1) ∨
  (x = 2 * W + 5 ∧ y = kf (2 * W) 2) ∨ (x = kf (2 * W) 2 ∧ y = kf (2 * W) 1) ∨
  (∃ i ≤ W, x = 3 + 2 * i ∧ y = kf (2 * W) (4 + 2 * i)) ∨
  (x = kf (2 * W) (2 * W + 4) ∧ y = kf (2 * W) 2) ∨
  (∃ t ≤ W, x = kf (2 * W) 1 ∧ y = kf (2 * W) (4 + 2 * t))

def FrSpES (W x y : ℕ) : Prop := FrSpE W x y ∨ FrSpE W y x

theorem fr_getD_cblocksE0 (m : ℕ) : ∀ i j t, t < i →
    (cblocksE m j i).getD (3 * t) (0, 0) = (3 + j + t, kf m (4 + j + t)) := by
  intro i; induction i with
  | zero => intro j t h; omega
  | succ i ih =>
    intro j t h
    cases t with
    | zero => simp [cblocksE]
    | succ t =>
      simp only [cblocksE, show 3 * (t + 1) = (3 * t) + 1 + 1 + 1 by omega, getD_cons_succ]
      rw [ih (j + 1) t (by omega)]
      simp only [show 3 + (j + 1) + t = 3 + j + (t + 1) by omega, show 4 + (j + 1) + t = 4 + j + (t + 1) by omega]

theorem fr_getD_head (m j : ℕ) (hj : j < 14) :
    (ctrFanE m).getD j (0, 0) = (cheadE m).getD j (0, 0) := by
  rw [ctrFanE, append_assoc, gD_app_left _ _ _ _ (by rw [show (cheadE _).length = 14 from rfl]; exact hj)]

theorem fr_getD_blk (m t : ℕ) (ht : t ≤ m) :
    (ctrFanE m).getD (14 + 3 * t) (0, 0) = (3 + t, kf m (4 + t)) := by
  have hA : (cheadE m).length = 14 := rfl
  have hB := length_cblocksE m (m + 1) 0
  rw [ctrFanE, append_assoc, gD_app_right _ _ _ _ (by rw [hA]; omega), hA,
    show 14 + 3 * t - 14 = 3 * t by omega,
    gD_app_left _ _ _ _ (by rw [hB]; omega), fr_getD_cblocksE0 _ _ 0 t (by omega)]
  try simp

theorem fr_getD_tl (m t : ℕ) (ht : t ≤ m) :
    (ctrFanE m).getD (14 + 3 * (m + 1) + (t + 1)) (0, 0) = (kf m 1, kf m (4 + t)) := by
  have hA : (cheadE m).length = 14 := rfl
  have hB := length_cblocksE m (m + 1) 0
  rw [ctrFanE, gD_app_right _ _ _ _ (by simp [hA, hB]),
    show (cheadE _ ++ cblocksE _ 0 _).length = 14 + 3 * (m + 1) by simp [hA, hB],
    show 14 + 3 * (m + 1) + (t + 1) - (14 + 3 * (m + 1)) = t + 1 by omega,
    getD_ctailE _ _ ht]

theorem fr_getD_dc (m : ℕ) :
    (ctrFanE m).getD (14 + 3 * (m + 1)) (0, 0) = (kf m (m + 4), kf m 2) := by
  have hA : (cheadE m).length = 14 := rfl
  have hB := length_cblocksE m (m + 1) 0
  rw [ctrFanE, gD_app_right _ _ _ _ (by simp [hA, hB]),
    show (cheadE _ ++ cblocksE _ 0 _).length = 14 + 3 * (m + 1) by simp [hA, hB],
    show 14 + 3 * (m + 1) - (14 + 3 * (m + 1)) = 0 by omega]
  rfl

/-- Every contract edge is a selected index. -/
theorem frCC_of_sp {W x y : ℕ} (h : FrSpE W x y) :
    ∃ i ∈ frCC W, (ctrFanE (2 * W)).getD i (0, 0) = (x, y) := by
  unfold FrSpE at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨j, hj, rfl, rfl⟩
  · exact ⟨0, by simp [frCC], by rw [fr_getD_head _ 0 (by omega)]; try rfl⟩
  · exact ⟨5, by simp [frCC], by rw [fr_getD_head _ 5 (by omega)]; try rfl⟩
  · exact ⟨6, by simp [frCC], by rw [fr_getD_head _ 6 (by omega)]; simp [cheadE]⟩
  · exact ⟨9, by simp [frCC], by rw [fr_getD_head _ 9 (by omega)]; try rfl⟩
  · refine ⟨14 + 3 * (2 * j), (mem_frCC _ _).mpr (Or.inr (Or.inl ⟨j, by omega, by omega⟩)), ?_⟩
    rw [fr_getD_blk _ _ (by omega)]
    try (simp only [Prod.mk.injEq]; constructor <;> omega)
  · refine ⟨14 + 3 * (2 * W + 1), (mem_frCC _ _).mpr (Or.inr (Or.inr (Or.inl (by omega)))), ?_⟩
    rw [fr_getD_dc]
  · refine ⟨14 + 3 * (2 * W + 1) + (2 * j + 1),
      (mem_frCC _ _).mpr (Or.inr (Or.inr (Or.inr ⟨j, by omega, by omega⟩))), ?_⟩
    rw [fr_getD_tl _ _ (by omega)]

/-- Every selected index is a contract edge. -/
theorem sp_of_frCC {W i : ℕ} (hi : i ∈ frCC W) :
    FrSpE W ((ctrFanE (2 * W)).getD i (0, 0)).1 ((ctrFanE (2 * W)).getD i (0, 0)).2 := by
  rw [mem_frCC] at hi
  rcases hi with (rfl | rfl | rfl | rfl) | ⟨j, hj, rfl⟩ | rfl | ⟨j, hj, rfl⟩
  · rw [fr_getD_head _ 0 (by omega)]; exact Or.inl ⟨rfl, rfl⟩
  · rw [fr_getD_head _ 5 (by omega)]; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rw [fr_getD_head _ 6 (by omega)]; exact Or.inr (Or.inr (Or.inl ⟨by simp [cheadE], rfl⟩))
  · rw [fr_getD_head _ 9 (by omega)]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · rw [show 14 + 6 * j = 14 + 3 * (2 * j) by ring, fr_getD_blk _ _ (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, by omega, by omega, by simp only [kf]; try omega⟩))))
  · rw [show 17 + 6 * W = 14 + 3 * (2 * W + 1) by ring, fr_getD_dc]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
  · rw [show 18 + 6 * W + 2 * j = 14 + 3 * (2 * W + 1) + (2 * j + 1) by ring, fr_getD_tl _ _ (by omega)]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl, rfl⟩)))))

theorem frSpE_not_ring_ring {W x y : ℕ} (hx : x < 2 * W + 7) (hy : y < 2 * W + 7) : ¬ FrSpES W x y := by
  intro h; unfold FrSpES FrSpE at h; simp only [kf] at h
  rcases h with (h|h|h|h|⟨j,hj,h⟩|h|⟨j,hj,h⟩) | (h|h|h|h|⟨j,hj,h⟩|h|⟨j,hj,h⟩) <;> omega

theorem mask_fanFr {W i : ℕ} (h : i ∈ frCC W) :
    (cfcontractMask (cfFanFr W)).getD i false = true := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  refine ⟨?_, h⟩
  rw [fanFr_prog, fr_ctrmsize_fanE]
  have := mem_frCC_lt h; omega

theorem frCC_of_mask {W i : ℕ} (h : (cfcontractMask (cfFanFr W)).getD i false = true) :
    i ∈ frCC W := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add] at h
  exact h.2

theorem bandL_fanE (m : ℕ) {i p : ℕ} (hi : i < 4 * m + 19) (hp : p < 2 * m + 12) :
    (bandL (fanProg (m + 6)) i).getD p false = true ↔
      p = ((ctrFanE m).getD i (0, 0)).1 ∨ p = ((ctrFanE m).getD i (0, 0)).2 := by
  have hL : ctrmsize (fanProg (m + 6)) = (ctrFanE m).length := by
    rw [length_ctrFanE, fr_ctrmsize_fanE]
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

theorem fan_adjRowE (m : ℕ) {k p : ℕ} (hk : k < 2 * m + 12) (hp : p < 2 * m + 12)
    (h : Adj m p k) : (adjRow (fanProg (m + 6)) k).getD p false = true := by
  rw [adjRow_fan, getD_map_range, if_pos hp]; exact h

/-- **Every contract coloring of the even fan (contract `frCC`) is Franklin-compatible.** -/
theorem fr_cc_compat (W : ℕ) {c : (cpmap (fanProg (2 * W + 6))).Dart → Color}
    (hc : (cpmap (fanProg (2 * W + 6))).map.CcColoring
      (listMask (cfcontractMask (cfFanFr W)) (ctrenum (fanProg (2 * W + 6)))) c) :
    ∃ φ, Franklin.FCompat (W + 2) φ ∧
      trace ((cpmap (fanProg (2 * W + 6))).cpring.map c) =
        (range (2 * W + 7)).map fun i => φ i + φ (i + 1) := by
  classical
  have hcfg : ConfigProg (fanProg (2 * W + 6)) := fanProg_isConfig _ (by omega)
  have hN : cprsize (fanProg (2 * W + 6)) + cpksize (fanProg (2 * W + 6)) = 2 * (2 * W) + 12 := by
    rw [cprsize_fan, cpksize_fan]; omega
  have hLl : ((cpmap (fanProg (2 * W + 6))).cpring ++ cpker (fanProg (2 * W + 6))).length = 2 * (2 * W) + 12 := by
    rw [length_L hcfg, hN]
  have hctr : ctrmsize (fanProg (2 * W + 6)) = 4 * (2 * W) + 19 := fr_ctrmsize_fanE (2 * W)
  let g : ℕ → Color := fun p => if h : p < 2 * (2 * W) + 12 then
    c (((cpmap (fanProg (2 * W + 6))).cpring ++ cpker (fanProg (2 * W + 6)))[p]'(by rw [hLl]; exact h)) else 0
  have hg : ∀ p (hp : p < ((cpmap (fanProg (2 * W + 6))).cpring ++ cpker (fanProg (2 * W + 6))).length),
      c ((cpmap (fanProg (2 * W + 6))).cpring ++ cpker (fanProg (2 * W + 6)))[p] = g p := by
    intro p hp; simp only [g, dif_pos (show p < 2 * (2 * W) + 12 by omega)]
  have hA : ∀ x y, FrSpE W x y → g x = g y := by
    intro x y hxy
    obtain ⟨i, hi, he⟩ := frCC_of_sp hxy
    have hil := mem_frCC_lt hi
    obtain ⟨a, b, ha, hb, hab, ba, bb, hcab⟩ :=
      ccColoring_band hcfg hc (by rw [hctr]; exact hil) (mask_fanFr hi)
    rw [hg a ha, hg b hb] at hcab
    have ea := (bandL_fanE (2 * W) hil (by omega)).mp ba
    have eb := (bandL_fanE (2 * W) hil (by omega)).mp bb
    rw [he] at ea eb
    simp only at ea eb
    rcases ea with rfl | rfl <;> rcases eb with rfl | rfl
    · exact absurd rfl hab
    · exact hcab
    · exact hcab.symm
    · exact absurd rfl hab
  have hB : ∀ k p, k < 2 * (2 * W) + 12 → p < 2 * (2 * W) + 12 → k ≠ p → Adj (2 * W) p k →
      g k = g p → FrSpES W k p := by
    intro k p hk hp hkp hadj heq
    have hk' : k < cprsize (fanProg (2 * W + 6)) + cpksize (fanProg (2 * W + 6)) := by omega
    have hp' : p < cprsize (fanProg (2 * W + 6)) + cpksize (fanProg (2 * W + 6)) := by omega
    obtain ⟨i, hi, hbit, bk, bp⟩ := ccColoring_link hcfg hc hk' hp' (fan_adjRowE (2 * W) hk hp hadj)
      (by rw [hg k (by omega), hg p (by omega)]; exact heq)
    have hiC := frCC_of_mask hbit
    have hil := mem_frCC_lt hiC
    have ek := (bandL_fanE (2 * W) hil hk).mp bk
    have ep := (bandL_fanE (2 * W) hil hp).mp bp
    have hs := sp_of_frCC hiC
    rcases ek with rfl | rfl <;> rcases ep with rfl | rfl
    · exact absurd rfl hkp
    · exact Or.inl hs
    · exact Or.inr hs
    · exact absurd rfl hkp
  let φ : ℕ → Color := fun i => if i < 2 * W + 7 then g i else g 0
  have hφ : ∀ i, i < 2 * W + 7 → φ i = g i := fun i hi => by simp [φ, hi]
  have hub1 : g 1 = g (kf (2 * W) 1) := by
    rw [hA 1 (kf (2 * W) 0) (Or.inl ⟨rfl, rfl⟩)]
    exact hA (kf (2 * W) 0) (kf (2 * W) 1) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  refine ⟨φ, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · show φ (2 * (W + 2) + 3) = φ 0
    simp [φ, show ¬ (2 * (W + 2) + 3 < 2 * W + 7) by omega]
  · intro i hi
    rw [show 2 * (W + 2) + 3 = 2 * W + 7 by omega] at hi
    have hadj := ring_adj (2 * W) i hi
    by_cases h6 : i = 2 * W + 6
    · subst h6
      rw [if_pos rfl] at hadj
      rw [hφ _ hi, show φ (2 * W + 6 + 1) = g 0 by simp [φ]]
      intro heq
      exact frSpE_not_ring_ring (by omega) (by omega)
        (hB 0 (2 * W + 6) (by omega) (by omega) (by omega) hadj heq.symm)
    · rw [if_neg h6] at hadj
      rw [hφ _ hi, hφ _ (by omega)]
      intro heq
      exact frSpE_not_ring_ring (by omega) (by omega)
        (hB (i + 1) i (by omega) (by omega) (by omega) hadj heq.symm)
  · intro k hk
    rw [hφ _ (by omega), hφ 1 (by omega), hub1]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hub1
    by_cases hkW : k ≤ W + 1
    · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
      rw [show 2 * (i + 1) + 1 = 3 + 2 * i by ring,
        hA (3 + 2 * i) (kf (2 * W) (4 + 2 * i))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, by omega, rfl, rfl⟩)))))]
      exact (hA (kf (2 * W) 1) (kf (2 * W) (4 + 2 * i))
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, by omega, rfl, rfl⟩))))))).symm
    · obtain rfl : k = W + 2 := by omega
      rw [show 2 * (W + 2) + 1 = 2 * W + 5 by ring,
        hA (2 * W + 5) (kf (2 * W) 2) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
        hA (kf (2 * W) 2) (kf (2 * W) 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))]
  · rw [hφ 0 (by omega), hφ 1 (by omega), hub1]
    intro heq
    have hadj : Adj (2 * W) 0 (kf (2 * W) 1) := adj_of_mem (by simp [fanE, headE])
    have := hB (kf (2 * W) 1) 0 (by simp [kf]; omega) (by omega) (by simp [kf]) hadj heq.symm
    exact absurd this (by unfold FrSpES FrSpE; simp only [kf]; omega)
  · rw [show 2 * (W + 2) + 2 = 2 * W + 6 by omega, hφ _ (by omega), hφ 1 (by omega), hub1]
    intro heq
    have hadj : Adj (2 * W) (2 * W + 6) (kf (2 * W) 1) := adj_of_mem (by simp [fanE, headE])
    have := hB (kf (2 * W) 1) (2 * W + 6) (by simp [kf]; omega) (by omega) (by simp [kf]) hadj heq.symm
    exact absurd this (by unfold FrSpES FrSpE; simp only [kf]; omega)
  · have hR : (cpmap (fanProg (2 * W + 6))).cpring.length = 2 * W + 7 := by
      rw [size_ring_cpmap, cprsize_fan]
    have hmap : (cpmap (fanProg (2 * W + 6))).cpring.map c = (range (2 * W + 7)).map φ := by
      apply ext_getElem (by simp [hR])
      intro j h1 h2
      simp only [getElem_map, getElem_range]
      rw [hφ j (by simpa using h2)]
      have hj : j < ((cpmap (fanProg (2 * W + 6))).cpring ++ cpker (fanProg (2 * W + 6))).length := by
        rw [hLl]; simp at h2; omega
      rw [← hg j hj, getElem_append_left]
    rw [hmap, trace_range φ (2 * W + 7) (by omega) (by simp [φ])]

/-- **Extendable, properly ring-colored traces are ring traces of the fan map** (every m). -/
theorem fanE_ext_ringTrace (m : ℕ) {φ : ℕ → Color} (hw : φ (m + 7) = φ 0)
    (hp : ∀ i < m + 7, φ i ≠ φ (i + 1)) (he : Franklin.ExtM (m + 4) φ) :
    (cpmap (fanProg (m + 6))).map.RingTrace (cpmap (fanProg (m + 6))).cpring
      ((range (m + 7)).map fun i => φ i + φ (i + 1)) := by
  have hcfg : ConfigProg (fanProg (m + 6)) := fanProg_isConfig _ (by omega)
  obtain ⟨c, v, hc0, hc6, hv, hvv, hv1, hvl⟩ := he
  rw [show m + 4 + 2 = m + 6 by omega] at hc6 hvl
  have hP := fanE_proper m φ c v hw hp hc0 hc6 hv hvv hv1 hvl
  have hN : cprsize (fanProg (m + 6)) + cpksize (fanProg (m + 6)) = 2 * m + 12 := by
    rw [cprsize_fan, cpksize_fan]; omega
  obtain ⟨k, hk, hkL⟩ := coloring_of_names hcfg (extG m φ c v) (by
    intro a b ha hb hab
    have hadj := fan_rowbit_adj (by omega) hab
    obtain ⟨e, he, h⟩ := adj_iff.mp hadj
    have := hP e he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at this; exact Ne.symm this
    · rw [h1, h2] at this; exact this)
  refine ⟨k, hk, ?_⟩
  have hR : (cpmap (fanProg (m + 6))).cpring.length = m + 7 := by
    rw [size_ring_cpmap, cprsize_fan]
  have hLl := length_L hcfg
  have hmap : (cpmap (fanProg (m + 6))).cpring.map k = (range (m + 7)).map φ := by
    apply ext_getElem (by simp [hR])
    intro j h1 h2
    simp only [getElem_map, getElem_range]
    simp only [length_map, length_range] at h2
    have hj : j < ((cpmap (fanProg (m + 6))).cpring ++ cpker (fanProg (m + 6))).length := by
      rw [hLl, hN]; omega
    have e := hkL j hj
    rw [List.getElem_append_left (by rw [hR]; omega)] at e
    rw [e]
    simp [extG, show j < m + 7 by omega]
  rw [hmap, trace_range φ _ (by omega) hw]

/-- **The coclosure condition for the even fan's full Franklin contract, every even hub
size `2W + 6`.** Every contract ring trace is itself a ring trace: no Kempe step. -/
theorem fanFr_coclosure (W : ℕ) : ∀ et : List Color,
    (cfmap (cfFanFr W)).map.CcRingTrace (cfcontract (cfFanFr W)) (cfring (cfFanFr W)).reverse et →
    KempeCoclosure ((cfmap (cfFanFr W)).map.RingTrace (cfring (cfFanFr W)).reverse) et := by
  intro et ⟨k, hk, het⟩
  change (cpmap (fanProg (2 * W + 6))).map.CcColoring
    (listMask (cfcontractMask (cfFanFr W)) (ctrenum (fanProg (2 * W + 6)))) k at hk
  change et = trace ((cpmap (fanProg (2 * W + 6))).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (fanProg (2 * W + 6))).map.RingTrace
    (cpmap (fanProg (2 * W + 6))).cpring.reverse.reverse) et
  rw [List.reverse_reverse]
  obtain ⟨φ, hφ, htr⟩ := fr_cc_compat W hk
  have hext := Franklin.franklin_ext (T := W + 2) (by omega) hφ
  rw [show 2 * (W + 2) = 2 * W + 4 by ring] at hext
  have hrt := fanE_ext_ringTrace (2 * W) (φ := φ)
    (by rw [show 2 * W + 7 = 2 * (W + 2) + 3 by ring]; exact hφ.wrap)
    (fun i hi => hφ.proper i (by omega)) hext
  intro P _ hP
  exact ⟨et, by rw [het.trans htr]; exact hrt, hP⟩

end FourColor

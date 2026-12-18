import FourColorGeometry.Franklin.FrLink
import FourColorGeometry.Franklin.FrLegal
import FourColorGeometry.Franklin.FrWords
import FourColorGeometry.Fan.FaceColor

/-! # Contract colorings of Franklin's wheel give contract-compatible frame words

Frame order = Lean ring order rotated by 2: rings `2, 3, .., 2m+7, 0, 1`.  Every even ring is in
the hub class `B`, so the frame word is `B t (B y)^(m+1) B x B xl`. -/

namespace FourColor

open _root_.List Hypermap

theorem frAlt (g : ℕ → Color) (b : Color) (n s : ℕ) (hs : ∀ m ≤ n, g (s + 2 * m) = b) :
    (range' s (2 * n + 1)).map g =
      ((range n).map (fun m => g (s + 1 + 2 * m))).flatMap (fun y => [b, y]) ++ [b] := by
  induction n generalizing s with
  | zero => simpa using hs 0 le_rfl
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega, range'_succ, range'_succ, range_succ_eq_map]
    simp only [map_cons, flatMap_cons, map_map]
    have h0 := hs 0 (by omega)
    simp only [mul_zero, add_zero] at h0
    rw [h0, ih (s + 1 + 1) (fun m hm => by
      rw [show s + 1 + 1 + 2 * m = s + 2 * (m + 1) by omega]; exact hs (m + 1) (by omega))]
    simp only [cons_append, nil_append, mul_zero, add_zero]
    rw [show (fun m => g (s + 1 + 2 * m)) ∘ Nat.succ = fun m => g (s + 1 + 1 + 1 + 2 * m) from
      funext fun m => by simp only [Function.comp]; congr 1; omega]

theorem bandL_fr (m : ℕ) {i p : ℕ} (hi : i < 5 * m + 23) (hp : p < 3 * m + 14) :
    (bandL (frN m) i).getD p false = true ↔
      p = ((frC m).getD i (0, 0)).1 ∨ p = ((frC m).getD i (0, 0)).2 := by
  have hL : ctrmsize (frN m) = (frC m).length := by rw [length_frC, ctrmsize_frN]
  have hb := ctrband_eq_band (frN m) (range (2 * m + 8)) (range' (kn m 0) (m + 6))
    (singleMask (ctrmsize (frN m)) i) (RYH_frN m) (frN_isConfig m).2
    (by rw [← fr_range]; exact nodup_range) (by simp [cprsize_frN])
    (by simp [cpksize_frN]) (by rw [length_singleMask])
  rw [ctrE_frN, hL] at hb
  rw [bandL, hL, hb]
  simp only [← map_append, ← fr_range]
  rw [getD_map_range, if_pos hp, band_single _ _ _ (by rw [length_frC]; omega)]
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h.symm

theorem mask_fr (m i : ℕ) : (cfcontractMask (cfFr m)).getD i false = true ↔ i ∈ frCC m := by
  rw [cfcontractMask, ctrmask, getD_ctrmaskRec]
  simp only [Bool.and_eq_true, decide_eq_true_eq, zero_add]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [cfFr_prog, ctrmsize_frN]; rw [mem_frCC] at h; unfold CCF at h; omega

theorem frCC_lt {m i : ℕ} (h : i ∈ frCC m) : i < 5 * m + 23 := by
  rw [mem_frCC] at h; unfold CCF at h; omega

theorem frC_head (m n : ℕ) (hn : n < 7) : (frC m).getD n (0, 0) = (frHeadC m).getD n (0, 0) := by
  rw [frC, getD_eq_getElem?_getD, append_assoc, getElem?_append_left (by rw [length_frHeadC]; omega),
    ← getD_eq_getElem?_getD]

theorem frC_blk (m t r : ℕ) (ht : t ≤ m) (hr : r < 4) :
    (frC m).getD (7 + (4 * t + r)) (0, 0) = (frBlkC m t).getD r (0, 0) := by
  have hHB : ((frHeadC m ++ frBlocksC m 0 (m + 1)).length) = 4 * m + 11 := by
    simp [length_frHeadC, length_frBlocksC]; omega
  rw [frC, getD_eq_getElem?_getD, getElem?_append_left (by rw [hHB]; omega), ← getD_eq_getElem?_getD,
    gD_app_right _ _ _ _ (by rw [length_frHeadC]; omega), length_frHeadC,
    show 7 + (4 * t + r) - 7 = 4 * t + r by omega, getD_frBlocksC m _ _ _ _ _ (by omega) hr, zero_add]

theorem frC_tl (m r : ℕ) : (frC m).getD (4 * m + 11 + r) (0, 0) = (frTailC m).getD r (0, 0) := by
  have hHB : ((frHeadC m ++ frBlocksC m 0 (m + 1)).length) = 4 * m + 11 := by
    simp [length_frHeadC, length_frBlocksC]; omega
  rw [frC, gD_app_right _ _ _ _ (by rw [hHB]; omega), hHB, show 4 * m + 11 + r - (4 * m + 11) = r by omega]

theorem frC_ych (m r : ℕ) (hr : r ≤ m + 1) :
    (frC m).getD (4 * m + 21 + r) (0, 0) = (3 * m + 13, 2 * m + 8 + (m + 2 - r)) := by
  rw [show 4 * m + 21 + r = 4 * m + 11 + (10 + r) by omega, frC_tl]
  have e : (frTailC m).getD (10 + r) (0, 0) = (frYchC m (m + 2 + 1)).getD r (0, 0) := by
    rw [frTailC, gD_app_right _ _ _ _ (by simp)]; simp
  rw [e, getD_frYchC m _ (m + 2) _ (by omega)]

theorem fr_ring_adj (m i : ℕ) (hi : i + 1 < 2 * m + 8) : AdjF m i (i + 1) := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ (4 ≤ i ∧ i ≤ 2 * m + 5) ∨ i = 2 * m + 6) with
    rfl | rfl | rfl | rfl | h | rfl
  · adjf
  · adjf
  · adjf
  · adjf
  · apply adjF_iff.mpr
    rcases Nat.mod_two_eq_zero_or_one i with he | ho
    · right; unfold FL; right; left; left; omega
    · left; unfold FL; right; left; left; omega
  · adjf

theorem fr_wrap_adj (m : ℕ) : AdjF m 0 (2 * m + 7) := by adjf

theorem fr_rowbit {m k p : ℕ} (hp : p < 3 * m + 14) (h : AdjF m p k) :
    (adjRow (frN m) k).getD p false = true := by
  rw [adjRow_fr, getD_map_range, if_pos hp]; simpa [AdjF] using h

theorem fr_rot2 (m : ℕ) (g : ℕ → Color) :
    ((range (2 * m + 8)).map g).rotate 2 = (range' 2 (2 * m + 6)).map g ++ [g 0, g 1] := by
  have : range (2 * m + 8) = range 2 ++ range' 2 (2 * m + 6) := by
    rw [show 2 * m + 8 = 2 + (2 * m + 6) by omega, range_add]; simp [range'_eq_map_range, add_comm]
  rw [this, map_append]
  have h := rotate_append_length_eq ((range 2).map g) ((range' 2 (2 * m + 6)).map g)
  rw [length_map, length_range] at h
  rw [h]; simp [range_succ]

theorem fr_split (m : ℕ) : range' 2 (2 * m + 6) = [2, 3] ++ range' 4 (2 * (m + 1) + 1) ++ [2 * m + 7] := by
  rw [show 2 * m + 6 = 2 + ((2 * (m + 1) + 1) + 1) by omega, ← range'_append (s := 2) (m := 2)]
  rw [← range'_append (s := 2 + 2) (m := 2 * (m + 1) + 1) (n := 1)]
  simp [range'_succ]; omega

/-- **Contract colorings of Franklin's wheel give contract-compatible frame words**, every `m`. -/
theorem fr_cc_compat (m : ℕ) {c : (cpmap (frN m)).Dart → Color}
    (hc : (cpmap (frN m)).map.CcColoring
      (listMask (cfcontractMask (cfFr m)) (ctrenum (frN m))) c) :
    Sym.FrLink.CompatFr (((cpmap (frN m)).cpring.map c).rotate 2) ∧
    (0 : Color) ∉ trace ((cpmap (frN m)).cpring.map c) := by
  classical
  have hcfg : ConfigProg (frN m) := frN_isConfig m
  have hN : cprsize (frN m) + cpksize (frN m) = 3 * m + 14 := by
    rw [cprsize_frN, cpksize_frN]; omega
  have hLl : ((cpmap (frN m)).cpring ++ cpker (frN m)).length = 3 * m + 14 := by
    rw [length_L hcfg, hN]
  have hms : ctrmsize (frN m) = 5 * m + 23 := ctrmsize_frN m
  let g : ℕ → Color := fun p => if h : p < 3 * m + 14 then
    c (((cpmap (frN m)).cpring ++ cpker (frN m))[p]'(by rw [hLl]; exact h)) else 0
  have hg : ∀ p (hp : p < ((cpmap (frN m)).cpring ++ cpker (frN m)).length),
      c ((cpmap (frN m)).cpring ++ cpker (frN m))[p] = g p := by
    intro p hp; simp only [g, dif_pos (show p < 3 * m + 14 by omega)]
  -- contract edges join equal colors
  have hEqI : ∀ i, CCF m i → g ((frC m).getD i (0, 0)).1 = g ((frC m).getD i (0, 0)).2 := by
    intro i hci
    have hi : i ∈ frCC m := mem_frCC.mpr hci
    have hbit := (mask_fr m i).mpr hi
    have hlt := frCC_lt hi
    obtain ⟨a, b, ha, hb, hab, ba, bb, hcab⟩ := ccColoring_band hcfg hc (by rw [hms]; exact hlt) hbit
    rw [hg a ha, hg b hb] at hcab
    rw [hLl] at ha hb
    rw [bandL_fr m hlt ha] at ba; rw [bandL_fr m hlt hb] at bb
    rcases ba with rfl | rfl <;> rcases bb with h2 | h2
    · exact absurd h2.symm hab
    · rw [h2] at hcab; exact hcab
    · rw [h2] at hcab; exact hcab.symm
    · exact absurd h2.symm hab
  -- adjacent faces in different classes get different colors
  have hne : ∀ k p, k < 3 * m + 14 → p < 3 * m + 14 → k ≠ p → AdjF m p k → ¬ SpSF m k p →
      g k ≠ g p := by
    intro k p hk hp hkp hadj hns heq
    obtain ⟨i, hi, hbit, bk, bp⟩ := ccColoring_link hcfg hc (by rw [hN]; exact hk)
      (by rw [hN]; exact hp) (fr_rowbit hp hadj) (by rw [hg k (by omega), hg p (by omega)]; exact heq)
    have hiC := (mask_fr m i).mp hbit
    have hlt := frCC_lt hiC
    rw [bandL_fr m hlt hk] at bk; rw [bandL_fr m hlt hp] at bp
    have hsp := sp_of_frCC (mem_frCC.mp hiC)
    apply hns
    rcases bk with h1 | h1 <;> rcases bp with h2 | h2
    · exact absurd (h1.trans h2.symm) hkp
    · rw [h1, h2]; exact hsp
    · rw [h1, h2]; exact hsp.symm
    · exact absurd (h1.trans h2.symm) hkp
  have hring : ∀ i, i + 1 < 2 * m + 8 → g i ≠ g (i + 1) := by
    intro i hi
    refine hne i (i + 1) (by omega) (by omega) (by omega) (adjF_symm (fr_ring_adj m i hi)) ?_
    unfold SpSF SpF; omega
  have hwrap : g 0 ≠ g (2 * m + 7) :=
    hne 0 (2 * m + 7) (by omega) (by omega) (by omega) (adjF_symm (fr_wrap_adj m)) (by unfold SpSF SpF; omega)
  -- the hub class
  have hK0 : g (2 * m + 8) = g (3 * m + 13) := by
    have := hEqI (4 * m + 19) (by unfold CCF; omega)
    rw [show 4 * m + 19 = 4 * m + 11 + 8 by omega, frC_tl] at this
    simpa [frTailC, kn, show 2 * m + 8 + (m + 5) = 3 * m + 13 by omega] using this
  have h0 : g 0 = g (3 * m + 13) := by
    rw [← hK0]; have := hEqI 1 (by unfold CCF; omega); rwa [frC_head m 1 (by omega)] at this
  have h2 : g 2 = g (3 * m + 13) := by
    rw [← hK0]; have := hEqI 2 (by unfold CCF; omega); rwa [frC_head m 2 (by omega)] at this
  have hY : ∀ t, t ≤ m → t % 2 = 0 → g (2 * m + 10 + t) = g (3 * m + 13) := by
    intro t ht he
    have := hEqI (4 * m + 21 + (m - t)) (by unfold CCF; omega)
    rw [frC_ych m _ (by omega), show 2 * m + 8 + (m + 2 - (m - t)) = 2 * m + 10 + t by omega] at this
    exact this.symm
  have hb1 : ∀ t, t ≤ m → t % 2 = 0 → g (2 * m + 4 - 2 * t) = g (3 * m + 13) := by
    intro t ht he
    rw [← hY t ht he]
    have := hEqI (7 + (4 * t + 1)) (by unfold CCF; omega)
    rw [frC_blk m t 1 ht (by omega)] at this
    simpa [frBlkC, kn, show 2 * m + 8 + (t + 2) = 2 * m + 10 + t by omega] using this
  have hb2 : ∀ t, t ≤ m → t % 2 = 0 → g (2 * m + 6 - 2 * t) = g (3 * m + 13) := by
    intro t ht he
    rw [← hY t ht he]
    have := hEqI (7 + (4 * t + 2)) (by unfold CCF; omega)
    rw [frC_blk m t 2 ht (by omega)] at this
    simpa [frBlkC, kn, show 2 * m + 8 + (t + 2) = 2 * m + 10 + t by omega] using this
  have h4o : m % 2 = 1 → g 4 = g (3 * m + 13) := by
    intro hm
    have e1 := hEqI (4 * m + 11) (by unfold CCF; omega)
    have e2 := hEqI (4 * m + 20) (by unfold CCF; omega)
    rw [show 4 * m + 11 = 4 * m + 11 + 0 by omega, frC_tl] at e1
    rw [show 4 * m + 20 = 4 * m + 11 + 9 by omega, frC_tl] at e2
    simp only [frTailC, kn, cons_append, getD_cons_zero, getD_cons_succ] at e1 e2
    rw [e1, e2, show 2 * m + 8 + (m + 5) = 3 * m + 13 by omega]
  have hB : ∀ p, p < 2 * m + 8 → p % 2 = 0 → g p = g (3 * m + 13) := by
    intro p hp he
    rcases (by omega : p = 0 ∨ p = 2 ∨ 4 ≤ p) with rfl | rfl | h4
    · exact h0
    · exact h2
    · rcases Nat.mod_two_eq_zero_or_one ((2 * m + 6 - p) / 2) with hd | hd
      · by_cases hlt : (2 * m + 6 - p) / 2 ≤ m
        · have := hb2 ((2 * m + 6 - p) / 2) hlt hd
          rwa [show 2 * m + 6 - 2 * ((2 * m + 6 - p) / 2) = p by omega] at this
        · obtain rfl : p = 4 := by omega
          exact h4o (by omega)
      · have := hb1 ((2 * m + 6 - p) / 2 - 1) (by omega) (by omega)
        rwa [show 2 * m + 4 - 2 * ((2 * m + 6 - p) / 2 - 1) = p by omega] at this
  -- the ring word
  have hR : (cpmap (frN m)).cpring.length = 2 * m + 8 := by rw [size_ring_cpmap, cprsize_frN]
  have hmap : (cpmap (frN m)).cpring.map c = (range (2 * m + 8)).map g := by
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    have hi : i < ((cpmap (frN m)).cpring ++ cpker (frN m)).length := by
      rw [hLl]; simp at h2; omega
    rw [← hg i hi, getElem_append_left]
  have hzf : (0 : Color) ∉ trace ((cpmap (frN m)).cpring.map c) := by
    let φ : ℕ → Color := fun i => if i < 2 * m + 8 then g i else g 0
    have hφ : (range (2 * m + 8)).map φ = (range (2 * m + 8)).map g := by
      apply map_congr_left; intro i hi; simp [φ, mem_range.mp hi]
    rw [hmap, ← hφ, H6T.trace_range φ (2 * m + 8) (by omega) (by simp [φ])]
    simp only [mem_map, mem_range, not_exists, not_and]
    intro i hi h0
    have h0 := Color.add_eq_zero_iff.mp h0
    by_cases h : i + 1 < 2 * m + 8
    · simp only [φ, if_pos hi, if_pos h] at h0; exact hring i h h0
    · simp only [φ, if_pos hi, if_neg h] at h0
      obtain rfl : i = 2 * m + 7 := by omega
      exact hwrap h0.symm
  refine ⟨?_, hzf⟩
  have hrun : (range' 4 (2 * (m + 1) + 1)).map g =
      ((range (m + 1)).map (fun i => g (4 + 1 + 2 * i))).flatMap (fun y => [g (3 * m + 13), y]) ++
        [g (3 * m + 13)] := by
    apply frAlt
    intro i hi
    exact hB _ (by omega) (by omega)
  rw [hmap, fr_rot2, fr_split, map_append, map_append, hrun, ← h0]
  simp only [map_cons, map_nil, h2, append_assoc, cons_append, nil_append]
  refine ⟨g (3 * m + 13), g 3, g (2 * m + 7), g 1, (range (m + 1)).map (fun i => g (4 + 1 + 2 * i)),
    by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]
  · rw [← h2]; exact Ne.symm (hring 2 (by omega))
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hr
    rw [mem_range] at hi
    rw [← hB (4 + 2 * i) (by omega) (by omega), show 4 + 1 + 2 * i = 4 + 2 * i + 1 by omega]
    exact Ne.symm (hring _ (by omega))
  · rw [← hB (2 * m + 6) (by omega) (by omega)]; exact Ne.symm (hring _ (by omega))
  · rw [← h0]; exact Ne.symm (hring 0 (by omega))

end FourColor

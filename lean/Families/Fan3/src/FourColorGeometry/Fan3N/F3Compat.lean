import FourColorGeometry.Fan3N.F3Bands
import FourColorGeometry.Fan3N.F3Link
import FourColorGeometry.H6.H6Compat

/-! # Contract colorings of the n − 3 fan give contract-compatible frame words

Frame order = Lean ring order rotated by 6: rings `6 .. m + 6` (stretch positions `3 .. k − 1`),
then `0, 1, 2` (`h_a h_b h_c`), then `3, 4, 5` (stretch positions `0, 1, 2`).
Hub class `B`: the hub, ring 3, the even rings `6 .. m + 4`, and for even `m` (JE) also ring `m + 6`.
For odd `m` (R1) the class `X` is `{ring m + 5, ring 0}`. -/

namespace FourColor.Sym.Fan3Link
open FourColor Color

/-- Frame words of contract colorings, even `m` (reducer JE). -/
def CompatE (w : List Color) : Prop :=
  ∃ (B ha hb hc p1 p2 : Color) (ys : List Color), 3 ≤ ys.length ∧
    w = (ys.flatMap fun y => [B, y]) ++ [B, ha, hb, hc, B, p1, p2] ∧
    (∀ y ∈ ys, y ≠ B) ∧ ha ≠ B ∧ hb ≠ B ∧ hb ≠ ha ∧ hc ≠ B ∧ hc ≠ hb ∧ p1 ≠ B ∧ p2 ≠ B ∧ p2 ≠ p1

/-- Frame words of contract colorings, odd `m` (reducer R1). -/
def CompatO (w : List Color) : Prop :=
  ∃ (B t0 X t2 hb hc p1 p2 : Color) (ys : List Color), 2 ≤ ys.length ∧
    w = (ys.flatMap fun y => [B, y]) ++ [B, t0, X, t2, X, hb, hc, B, p1, p2] ∧
    (∀ y ∈ ys, y ≠ B) ∧ t0 ≠ B ∧ X ≠ t0 ∧ X ≠ B ∧ t2 ≠ X ∧ hb ≠ X ∧ hb ≠ B ∧ hc ≠ B ∧ hc ≠ hb ∧
    p1 ≠ B ∧ p2 ≠ B ∧ p2 ≠ p1

end FourColor.Sym.Fan3Link

namespace FourColor

open _root_.List Hypermap

theorem f3_ring_adj (m i : ℕ) (hi : i + 1 < m + 7) : Adj3 m i (i + 1) := by
  rw [adj3_iff_fep]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ (4 ≤ i ∧ i ≤ m + 4) ∨ i = m + 5) with
    rfl | rfl | rfl | rfl | h | rfl
  · right; unfold FEP3; left; omega
  · left; unfold FEP3; right; right; left; omega
  · right; unfold FEP3; right; right; right; right; right; right; right; right; left; omega
  · left; unfold FEP3; right; right; right; right; right; right; right; right; right; right; left; omega
  · left; unfold FEP3; right; right; right; right; right; right; right; right; right; right; right; right; right
    left; omega
  · right; unfold FEP3; right; right; right; left; omega

theorem f3_wrap_adj (m : ℕ) : Adj3 m 0 (m + 6) := by
  rw [adj3_iff_fep]; right; unfold FEP3; right; right; right; right; right; left; omega

theorem f3_rowbit {m k p : ℕ} (hp : p < 2 * m + 11) (h : Adj3 m p k) :
    (adjRow (fan3N (m + 6)) k).getD p false = true := by
  rw [adjRow_fan3, getD_map_range, if_pos hp]; simpa [Adj3] using h

theorem f3_rot6 (m : ℕ) (g : ℕ → Color) :
    ((range (m + 7)).map g).rotate 6 = (range' 6 (m + 1)).map g ++ (range 6).map g := by
  have : range (m + 7) = range 6 ++ range' 6 (m + 1) := by
    rw [show m + 7 = 6 + (m + 1) by omega, range_add]; simp [range'_eq_map_range, add_comm]
  rw [this, map_append]
  have h := rotate_append_length_eq ((range 6).map g) ((range' 6 (m + 1)).map g)
  rwa [length_map, length_range] at h

/-- **Contract colorings of the n − 3 fan give contract-compatible frame words**, every `m ≥ 6`. -/
theorem f3_cc_compat (m : ℕ) (hm : 6 ≤ m) {c : (cpmap (fan3N (m + 6))).Dart → Color}
    (hc : (cpmap (fan3N (m + 6))).map.CcColoring
      (listMask (cfcontractMask (cfFan3N m)) (ctrenum (fan3N (m + 6)))) c) :
    (m % 2 = 0 → Sym.Fan3Link.CompatE (((cpmap (fan3N (m + 6))).cpring.map c).rotate 6)) ∧
    (m % 2 = 1 → Sym.Fan3Link.CompatO (((cpmap (fan3N (m + 6))).cpring.map c).rotate 6)) ∧
    (0 : Color) ∉ trace ((cpmap (fan3N (m + 6))).cpring.map c) := by
  classical
  have hcfg : ConfigProg (fan3N (m + 6)) := fan3N_isConfig (m + 6) (by omega)
  have hN : cprsize (fan3N (m + 6)) + cpksize (fan3N (m + 6)) = 2 * m + 11 := by
    rw [cprsize_fan3, cpksize_fan3]; omega
  have hLl : ((cpmap (fan3N (m + 6))).cpring ++ cpker (fan3N (m + 6))).length = 2 * m + 11 := by
    rw [length_L hcfg, hN]
  have hms : ctrmsize (fan3N (m + 6)) = 4 * m + 16 := ctrmsize_fan3 m
  let g : ℕ → Color := fun p => if h : p < 2 * m + 11 then
    c (((cpmap (fan3N (m + 6))).cpring ++ cpker (fan3N (m + 6)))[p]'(by rw [hLl]; exact h)) else 0
  have hg : ∀ p (hp : p < ((cpmap (fan3N (m + 6))).cpring ++ cpker (fan3N (m + 6))).length),
      c ((cpmap (fan3N (m + 6))).cpring ++ cpker (fan3N (m + 6)))[p] = g p := by
    intro p hp; simp only [g, dif_pos (show p < 2 * m + 11 by omega)]
  -- equal across contract pairs
  have hEq : ∀ x y, Sp3 m x y → g x = g y := by
    intro x y hxy
    obtain ⟨i, hi, hie⟩ := sp3_idx m hxy
    have hbit := (mask_fan3 m i).mpr hi
    have hlt := fan3CC_lt hi
    obtain ⟨a, b, ha, hb, hab, ba, bb, hcab⟩ := ccColoring_band hcfg hc (by rw [hms]; exact hlt) hbit
    rw [hg a ha, hg b hb] at hcab
    rw [hLl] at ha hb
    rw [bandL_fan3 m hlt ha] at ba; rw [bandL_fan3 m hlt hb] at bb
    rw [hie] at ba bb; simp only at ba bb
    rcases ba with rfl | rfl <;> rcases bb with rfl | rfl <;>
      first | exact absurd rfl hab | exact hcab | exact hcab.symm
  -- equal adjacent faces are contract pairs
  have hne : ∀ k p, k < 2 * m + 11 → p < 2 * m + 11 → k ≠ p → Adj3 m p k → ¬ SpS3 m k p →
      g k ≠ g p := by
    intro k p hk hp hkp hadj hns heq
    obtain ⟨i, hi, hbit, bk, bp⟩ := ccColoring_link hcfg hc (by rw [hN]; exact hk)
      (by rw [hN]; exact hp) (f3_rowbit hp hadj) (by rw [hg k (by omega), hg p (by omega)]; exact heq)
    have hiC := (mask_fan3 m i).mp hbit
    have hlt := fan3CC_lt hiC
    rw [bandL_fan3 m hlt hk] at bk; rw [bandL_fan3 m hlt hp] at bp
    have hsp : SpS3 m _ _ := Or.inl (sp3_of_cc (mem_fan3CC.mp hiC))
    apply hns
    rcases bk with h1 | h1 <;> rcases bp with h2 | h2
    · exact absurd (h1.trans h2.symm) hkp
    · rw [h1, h2]; exact hsp
    · rw [h1, h2]; exact hsp.symm
    · exact absurd (h1.trans h2.symm) hkp
  have hring : ∀ i, i + 1 < m + 7 → g i ≠ g (i + 1) := by
    intro i hi
    refine hne i (i + 1) (by omega) (by omega) (by omega) (adj3_symm (f3_ring_adj m i hi)) ?_
    unfold SpS3 Sp3; omega
  have hwrap : g 0 ≠ g (m + 6) :=
    hne 0 (m + 6) (by omega) (by omega) (by omega) (adj3_symm (f3_wrap_adj m)) (by unfold SpS3 Sp3; omega)
  -- the hub class
  have blk : ∀ x, 6 ≤ x → x ≤ m + 4 → x % 2 = 0 → g x = g (m + 7) := by
    intro x h1 h2 h3
    rw [hEq x (x + m + 5) (by unfold Sp3; omega)]
    exact (hEq (m + 7) (x + m + 5) (by unfold Sp3; omega)).symm
  have h3B : g 3 = g (m + 7) := by
    rw [hEq 3 (m + 9) (by unfold Sp3; omega)]; exact (hEq (m + 7) (m + 9) (by unfold Sp3; omega)).symm
  have hubN : ∀ p, p ≤ 2 → g p ≠ g (m + 7) := fun p hp =>
    Ne.symm (hne (m + 7) p (by omega) (by omega) (by omega) (hub_ring3 m p hp) (by unfold SpS3 Sp3; omega))
  -- the ring word
  have hR : (cpmap (fan3N (m + 6))).cpring.length = m + 7 := by rw [size_ring_cpmap, cprsize_fan3]
  have hmap : (cpmap (fan3N (m + 6))).cpring.map c = (range (m + 7)).map g := by
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    have hi : i < ((cpmap (fan3N (m + 6))).cpring ++ cpker (fan3N (m + 6))).length := by
      rw [hLl]; simp at h2; omega
    rw [← hg i hi, getElem_append_left]
  have h6 : (range 6).map g = [g 0, g 1, g 2, g 3, g 4, g 5] := by simp [range_succ]
  have hzf : (0 : Color) ∉ trace ((cpmap (fan3N (m + 6))).cpring.map c) := by
    let φ : ℕ → Color := fun i => if i < m + 7 then g i else g 0
    have hφ : (range (m + 7)).map φ = (range (m + 7)).map g := by
      apply map_congr_left; intro i hi; simp [φ, mem_range.mp hi]
    rw [hmap, ← hφ, H6T.trace_range φ (m + 7) (by omega) (by simp [φ])]
    simp only [mem_map, mem_range, not_exists, not_and]
    intro i hi h0
    have h0 := Color.add_eq_zero_iff.mp h0
    by_cases h : i + 1 < m + 7
    · simp only [φ, if_pos hi, if_pos h] at h0; exact hring i h h0
    · simp only [φ, if_pos hi, if_neg h] at h0
      obtain rfl : i = m + 6 := by omega
      exact hwrap h0.symm
  refine ⟨fun hpar => ?_, fun hpar => ?_, hzf⟩
  · -- even m: JE
    have hE : g (m + 6) = g (m + 7) := by
      rw [hEq (m + 6) (m + 8) (by unfold Sp3; omega)]; exact hEq (m + 8) (m + 7) (by unfold Sp3; omega)
    have hrun : (range' 6 (2 * (m / 2) + 1)).map g =
        ((range (m / 2)).map (fun i => g (6 + 1 + 2 * i))).flatMap (fun y => [g (m + 7), y]) ++
          [g (m + 7)] := by
      apply map_range'_alt6'
      intro i hi
      by_cases hl : i = m / 2
      · subst hl; rw [show 6 + 2 * (m / 2) = m + 6 by omega]; exact hE
      · exact blk _ (by omega) (by omega) (by omega)
    rw [hmap, f3_rot6, show m + 1 = 2 * (m / 2) + 1 by omega, hrun, h6, h3B]
    refine ⟨g (m + 7), g 0, g 1, g 2, g 4, g 5, (range (m / 2)).map (fun i => g (6 + 1 + 2 * i)),
      by simp; omega, by simp, ?_, ?_, hubN 1 (by omega), Ne.symm (hring 0 (by omega)), ?_,
      Ne.symm (hring 1 (by omega)), ?_, ?_, Ne.symm (hring 4 (by omega))⟩
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hr
      rw [mem_range] at hi
      rw [← blk (6 + 2 * i) (by omega) (by omega) (by omega), show 6 + 1 + 2 * i = 6 + 2 * i + 1 by omega]
      exact Ne.symm (hring _ (by omega))
    · rw [← hE]; exact hwrap
    · rw [← h3B]; exact hring 2 (by omega)
    · rw [← h3B]; exact Ne.symm (hring 3 (by omega))
    · rw [← blk 6 (by omega) (by omega) (by omega)]; exact hring 5 (by omega)
  · -- odd m: R1
    have hX : g (m + 5) = g 0 := by
      rw [hEq (m + 5) (m + 8) (by unfold Sp3; omega)]; exact (hEq 0 (m + 8) (by unfold Sp3; omega)).symm
    have hrun : (range' 6 (2 * ((m - 3) / 2) + 1)).map g =
        ((range ((m - 3) / 2)).map (fun i => g (6 + 1 + 2 * i))).flatMap (fun y => [g (m + 7), y]) ++
          [g (m + 7)] := by
      apply map_range'_alt6'
      intro i hi
      exact blk _ (by omega) (by omega) (by omega)
    have hsplit : range' 6 (m + 1) = range' 6 (2 * ((m - 3) / 2) + 1) ++ [m + 4, m + 5, m + 6] := by
      rw [show [m + 4, m + 5, m + 6] = range' (6 + (2 * ((m - 3) / 2) + 1)) 3 by
        rw [show 6 + (2 * ((m - 3) / 2) + 1) = m + 4 by omega]; simp [range'_succ],
        range'_append_1, show 2 * ((m - 3) / 2) + 1 + 3 = m + 1 by omega]
    have hB3 : g (m + 3) = g (m + 7) := blk _ (by omega) (by omega) (by omega)
    rw [hmap, f3_rot6, hsplit, map_append, hrun, h6, h3B]
    simp only [map_cons, map_nil, hX]
    refine ⟨g (m + 7), g (m + 4), g 0, g (m + 6), g 1, g 2, g 4, g 5,
      (range ((m - 3) / 2)).map (fun i => g (6 + 1 + 2 * i)), by simp; omega, by simp, ?_, ?_, ?_,
      hubN 0 (by omega), ?_, Ne.symm (hring 0 (by omega)), hubN 1 (by omega), ?_,
      Ne.symm (hring 1 (by omega)), ?_, ?_, Ne.symm (hring 4 (by omega))⟩
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hr
      rw [mem_range] at hi
      rw [← blk (6 + 2 * i) (by omega) (by omega) (by omega), show 6 + 1 + 2 * i = 6 + 2 * i + 1 by omega]
      exact Ne.symm (hring _ (by omega))
    · rw [← hB3]; exact Ne.symm (hring (m + 3) (by omega))
    · rw [← hX]; exact Ne.symm (hring (m + 4) (by omega))
    · rw [← hX]; exact Ne.symm (hring (m + 5) (by omega))
    · rw [← h3B]; exact hring 2 (by omega)
    · rw [← h3B]; exact Ne.symm (hring 3 (by omega))
    · rw [← blk 6 (by omega) (by omega) (by omega)]; exact hring 5 (by omega)

end FourColor


import FourColorGeometry.TH.THA

/-! # Spider plus satellite: what a coloring of the contracted map says about the ring

For any mixed wheel and any satellite face `s`: a coloring of the contracted map gives ring
colors `g` (by name) such that every foot of a leg has the hub's color, the odd ring neighbors
of the satellite face share one color, and adjacent ring names have different colors. -/

namespace FourColor
namespace TH

open _root_.List Hypermap MW

variable {mid : List Bool} {last : Bool} {s : ℕ}

theorem mwE_wrap : (0, rq mid last + 1 - 1) ∈ mwE mid last := by
  simp [mwE]

theorem th_cc_ring (hm : mid ≠ []) {c : (cpmap (mwProg mid last)).Dart → Color}
    (hc : (cpmap (mwProg mid last)).map.CcColoring
      (listMask (cfcontractMask (cfTH mid last s)) (ctrenum (mwProg mid last))) c) :
    ∃ g : ℕ → Color, (cpmap (mwProg mid last)).cpring.map c = (range (rq mid last + 1)).map g ∧
      (∀ j < mid.length + 2, legB mid last j = true → ∀ x < rq mid last + 1, x % 2 = 0 →
        WAdj mid last (rq mid last + 1) j x → g x = g (rq mid last + 1 + (mid.length + 2))) ∧
      (∀ x y, x < rq mid last + 1 → y < rq mid last + 1 → x % 2 = 1 → y % 2 = 1 →
        WAdj mid last (rq mid last + 1) s x → WAdj mid last (rq mid last + 1) s y → s < mid.length + 2 →
        g x = g y) ∧
      (∀ x, 1 ≤ x → x < rq mid last + 1 → g x ≠ g (x - 1)) ∧
      g 0 ≠ g (rq mid last + 1 - 1) := by
  classical
  have hcfg : ConfigProg (mwProg mid last) := mw_isConfig mid last hm
  have rqg := rq_ge mid last
  set R := rq mid last + 1 with hRdef
  set n := mid.length + 2 with hndef
  have hN : cprsize (mwProg mid last) + cpksize (mwProg mid last) = R + (n + 1) := by
    rw [cprsize_mw, cpksize_mw]
  have hLl : ((cpmap (mwProg mid last)).cpring ++ cpker (mwProg mid last)).length = R + (n + 1) := by
    rw [length_L hcfg, hN]
  let g : ℕ → Color := fun p => if h : p < R + (n + 1) then
    c (((cpmap (mwProg mid last)).cpring ++ cpker (mwProg mid last))[p]'(by rw [hLl]; exact h)) else 0
  have hg : ∀ p (hp : p < ((cpmap (mwProg mid last)).cpring ++ cpker (mwProg mid last)).length),
      c ((cpmap (mwProg mid last)).cpring ++ cpker (mwProg mid last))[p] = g p := by
    intro p hp; simp only [g, dif_pos (show p < R + (n + 1) by omega)]
  have hEq : ∀ a b, (a, b) ∈ mwC mid last → TS mid last s a b → g a = g b := by
    intro a b hab hsp
    obtain ⟨i, hi, hget⟩ := mem_iff_getElem.mp hab
    have hgetD : (mwC mid last).getD i (0, 0) = (a, b) := by
      rw [getD_eq_getElem?_getD, getElem?_eq_getElem hi, hget]; rfl
    have hiCC : i ∈ thCC mid last s := mem_thCC.mpr ⟨hi, by rw [hgetD]; exact hsp⟩
    have hbit := (mask_th hm i).mpr hiCC
    have hlt : i < ctrmsize (mwProg mid last) := by rw [ctrmsize_mw hm]; exact hi
    obtain ⟨a', b', ha, hb, hab', ba, bb, hcab⟩ := ccColoring_band hcfg hc hlt hbit
    rw [hg a' ha, hg b' hb] at hcab
    rw [hLl] at ha hb
    rw [bandL_mw hm hi ha, hgetD] at ba; rw [bandL_mw hm hi hb, hgetD] at bb
    simp only at ba bb
    rcases ba with rfl | rfl <;> rcases bb with h2 | h2
    · exact absurd h2.symm hab'
    · rw [h2] at hcab; exact hcab
    · rw [h2] at hcab; exact hcab.symm
    · exact absurd h2.symm hab'
  have hEq' : ∀ a b, ((a, b) ∈ mwC mid last ∨ (b, a) ∈ mwC mid last) → TS mid last s a b → g a = g b := by
    rintro a b (h | h) hsp
    · exact hEq a b h hsp
    · exact (hEq b a h (ts_symm hsp)).symm
  have hne : ∀ k p, k < R + (n + 1) → p < R + (n + 1) →
      ((adjRows (mwProg mid last)).getD k []).getD p false = true → ¬ TS mid last s k p →
      g k ≠ g p := by
    intro k p hk hp hbit hns heq
    have hbit' : (adjRow (mwProg mid last) k).getD p false = true := by
      unfold adjRows at hbit; rw [hN, getD_map_range, if_pos hk] at hbit; exact hbit
    obtain ⟨i, hi, hmk, bk, bp⟩ := ccColoring_link hcfg hc (by rw [hN]; exact hk)
      (by rw [hN]; exact hp) hbit' (by rw [hg k (by omega), hg p (by omega)]; exact heq)
    have hiC := (mask_th hm i).mp hmk
    have hiL := (mem_thCC.mp hiC).1
    have hsp := (mem_thCC.mp hiC).2
    rw [bandL_mw hm hiL hk] at bk; rw [bandL_mw hm hiL hp] at bp
    apply hns
    rcases bk with h1 | h1 <;> rcases bp with h2 | h2
    · rw [h1, h2] at hbit
      exact absurd (rows_str hm hbit) (fun hs => str_irrefl hs)
    · rw [h1, h2]; exact hsp
    · rw [h1, h2]; exact ts_symm hsp
    · rw [h1, h2] at hbit
      exact absurd (rows_str hm hbit) (fun hs => str_irrefl hs)
  have ring_not_ts : ∀ x y, x < R → y < R → ¬ TS mid last s x y := by
    intro x y hx hy h
    rcases h with h | h
    · unfold MW.SpS MW.SpE at h; omega
    · unfold SatS at h; omega
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · have hR : (cpmap (mwProg mid last)).cpring.length = R := by rw [size_ring_cpmap, cprsize_mw]
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    have hi : i < ((cpmap (mwProg mid last)).cpring ++ cpker (mwProg mid last)).length := by
      rw [hLl]; simp at h2; omega
    rw [← hg i hi, getElem_append_left]
  · intro j hj hl x hx hxe hw
    have hleg : TS mid last s (R + j) (R + n) :=
      Or.inl (Or.inr ⟨by omega, by omega, by rw [show R + j - (rq mid last + 1) = j by omega]; exact hl,
        Or.inl rfl⟩)
    have hfoot : TS mid last s x (R + j) :=
      Or.inl (Or.inl ⟨by omega, by omega, by rw [show R + j - (rq mid last + 1) = j by omega]; exact hl,
        Or.inr ⟨hx, hxe, by rw [show R + j - (rq mid last + 1) = j by omega]; exact hw⟩⟩)
    rw [hEq' _ _ (Or.inl (mem_mwC_wheel hm hj hw)) hfoot]
    exact hEq' _ _ (mem_mwC_hub (last := last) hm hj) hleg
  · intro x y hx hy hxo hyo hwx hwy hs
    have ex : TS mid last s x (R + s) := Or.inr (Or.inr ⟨rfl, hx, hxo, hwx⟩)
    have ey : TS mid last s y (R + s) := Or.inr (Or.inr ⟨rfl, hy, hyo, hwy⟩)
    rw [hEq' _ _ (Or.inl (mem_mwC_wheel hm hs hwx)) ex, hEq' _ _ (Or.inl (mem_mwC_wheel hm hs hwy)) ey]
  · intro x h1 hx heq
    have hbit := str_rows (last := last) hm (k := x) (p := x - 1) (by omega) (by omega)
      ((ring_mwE h1 hx).symm)
    exact hne x (x - 1) (by omega) (by omega) hbit (ring_not_ts _ _ hx (by omega)) heq
  · intro heq
    have hbit := str_rows (last := last) hm (k := 0) (p := R - 1) (by omega) (by omega)
      (Or.inr mwE_wrap)
    exact hne 0 (R - 1) (by omega) (by omega) hbit (ring_not_ts _ _ (by omega) (by omega)) heq

end TH
end FourColor

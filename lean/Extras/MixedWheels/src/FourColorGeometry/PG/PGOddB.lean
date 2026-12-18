import FourColorGeometry.PG.PGOddA
import FourColorGeometry.PG.PGCompat

/-! # Gap wheel, odd hub degree: the extension (no Kempe change) and the theorem

`j` even, `2 ≤ j`, ring `R = j + 4`.  A coloring of the contracted map gives ring colors `fn`
with every foot (name `1` and the odd names `≥ 5`) in the hub's color `B`, `fn 4 = fn 2 = D`
and adjacent ring names different.  Color the hub `B`; the pairs `(w_{2t}, w_{2t+1})`,
`2t + 2 ≤ j`, left to right as in the even case; `w_j` a color `cs ∉ {B, D}`, equal to
`q = fn 3` unless `q = B`; `w_{j+1}` the fourth color `B + D + cs`.  The chain only has to
hand on a color different from `cs` (pair-chain lemma). -/

namespace FourColor
namespace PG

open _root_.List Hypermap StromquistPort MW Color

theorem last_spec (B D q : Color) (hBD : B ≠ D) (hqD : q ≠ D) :
    let cs := if q = B then firstNot [B, D, D] else q
    cs ≠ B ∧ cs ≠ D ∧ B + D + cs ≠ B ∧ B + D + cs ≠ D ∧ B + D + cs ≠ cs ∧ B + D + cs ≠ q := by
  revert B D q; decide

variable (j : ℕ) (fn : ℕ → Color) (B : Color)

def cS2 : Color := if fn 3 = B then firstNot [B, fn 2, fn 2] else fn 3

def incP2 : ℕ → Color
  | 0 => fn 2
  | t + 1 => (nxt B (aC j fn t) (incP2 t) (cS2 fn B)).2

def wc2 (i : ℕ) : Color :=
  if i = j + 1 then B + fn 2 + cS2 fn B
  else if i = j then cS2 fn B
  else if i % 2 = 0 then (nxt B (aC j fn (i / 2)) (incP2 j fn B (i / 2)) (cS2 fn B)).1
  else (nxt B (aC j fn (i / 2)) (incP2 j fn B (i / 2)) (cS2 fn B)).2

/-- **the extension, odd hub degree** -/
def colE2 (x : ℕ) : Color :=
  if x < j + 4 then fn x else if x = j + 4 + (j + 2) then B else wc2 j fn B (x - (j + 4))

def Foot2 (x : ℕ) : Prop := x = 1 ∨ (5 ≤ x ∧ x % 2 = 1)

variable {j fn B}

section
variable (hj : j % 2 = 0) (hj2 : 2 ≤ j) (hf : ∀ x < j + 4, Foot2 x → fn x = B) (hz : fn 4 = fn 2)
  (hr : ∀ x y, x < j + 4 → y < j + 4 → (x = y + 1 ∨ (x = 0 ∧ y = j + 3)) → fn x ≠ fn y)
include hj hj2 hf hr

omit hz in
theorem nonfoot2 {x : ℕ} (hx : x < j + 4) (hn : ¬ Foot2 x) (h3 : x ≠ 3) : fn x ≠ B := by
  unfold Foot2 at hn
  by_cases h0 : x = 0
  · subst h0; rw [← hf 1 (by omega) (Or.inl rfl)]; exact (hr 1 0 (by omega) (by omega) (Or.inl rfl)).symm
  by_cases h2 : x = 2
  · subst h2; rw [← hf 1 (by omega) (Or.inl rfl)]; exact hr 2 1 (by omega) (by omega) (Or.inl rfl)
  · rw [← hf (x + 1) (by omega) (by right; omega)]; exact (hr (x + 1) x (by omega) hx (Or.inl rfl)).symm

omit hz in
theorem cs2_spec : cS2 fn B ≠ B ∧ cS2 fn B ≠ fn 2 ∧ B + fn 2 + cS2 fn B ≠ B ∧ B + fn 2 + cS2 fn B ≠ fn 2 ∧
    B + fn 2 + cS2 fn B ≠ cS2 fn B ∧ B + fn 2 + cS2 fn B ≠ fn 3 :=
  last_spec B (fn 2) (fn 3) (nonfoot2 hj hj2 hf hr (by omega) (by unfold Foot2; omega) (by omega)).symm
    (hr 3 2 (by omega) (by omega) (Or.inl rfl))

omit hz in
theorem aC_ne2 {t : ℕ} (ht : 2 * t + 2 ≤ j) : B ≠ aC j fn t := by
  unfold aC; split_ifs with h
  · exact (nonfoot2 hj hj2 hf hr (by omega) (by unfold Foot2; omega) (by omega)).symm
  · exact (nonfoot2 hj hj2 hf hr (by omega) (by unfold Foot2; omega) (by omega)).symm

omit hj hj2 hf hr in
theorem incP2_ne (hc : fn 2 ≠ cS2 fn B) : ∀ t, incP2 j fn B t ≠ cS2 fn B
  | 0 => hc
  | t + 1 => nxt_cs _ _ _ _ (incP2_ne hc t)

omit hz in
theorem incP2_ne' (t : ℕ) : incP2 j fn B t ≠ cS2 fn B :=
  incP2_ne (cs2_spec hj hj2 hf hr).2.1.symm t

omit hz in
theorem pair_spec2 {t : ℕ} (ht : 2 * t + 2 ≤ j) :
    let p := nxt B (aC j fn t) (incP2 j fn B t) (cS2 fn B)
    p.1 ≠ B ∧ p.1 ≠ aC j fn t ∧ p.2 ≠ B ∧ p.2 ≠ aC j fn t ∧ p.1 ≠ p.2 ∧ p.1 ≠ incP2 j fn B t :=
  nxt_spec _ _ _ _ (aC_ne2 hj hj2 hf hr ht) (cs2_spec hj hj2 hf hr).1 (incP2_ne' hj hj2 hf hr t)

omit hj2 hf hr hz in
theorem wc2_even {t : ℕ} (ht : 2 * t + 2 ≤ j) :
    wc2 j fn B (2 * t) = (nxt B (aC j fn t) (incP2 j fn B t) (cS2 fn B)).1 := by
  unfold wc2; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 2 * t / 2 = t by omega]

omit hj2 hf hr hz in
theorem wc2_odd {t : ℕ} (ht : 2 * t + 2 ≤ j) :
    wc2 j fn B (2 * t + 1) = (nxt B (aC j fn t) (incP2 j fn B t) (cS2 fn B)).2 := by
  unfold wc2; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (2 * t + 1) / 2 = t by omega]

omit hj hj2 hf hr hz in
theorem wc2_last : wc2 j fn B (j + 1) = B + fn 2 + cS2 fn B := by unfold wc2; rw [if_pos rfl]

omit hj hj2 hf hr hz in
theorem wc2_j : wc2 j fn B j = cS2 fn B := by unfold wc2; rw [if_neg (by omega), if_pos rfl]

omit hz in
theorem wc2_ne_B {i : ℕ} (hi : i < j + 2) : wc2 j fn B i ≠ B := by
  have cs := cs2_spec hj hj2 hf hr
  by_cases hl : i = j + 1
  · subst hl; rw [wc2_last]; exact cs.2.2.1
  by_cases hl' : i = j
  · subst hl'; rw [wc2_j]; exact cs.1
  obtain ⟨t, rfl | rfl⟩ : ∃ t, i = 2 * t ∨ i = 2 * t + 1 := ⟨i / 2, by omega⟩
  · rw [wc2_even hj (by omega)]; exact (pair_spec2 hj hj2 hf hr (by omega)).1
  · rw [wc2_odd hj (by omega)]; exact (pair_spec2 hj hj2 hf hr (by omega)).2.2.1

omit hz in
theorem ww2_ne {i : ℕ} (hi : i + 1 < j + 2) : wc2 j fn B (i + 1) ≠ wc2 j fn B i := by
  have cs := cs2_spec hj hj2 hf hr
  by_cases hl : i = j
  · subst hl; rw [wc2_last, wc2_j]; exact cs.2.2.2.2.1
  by_cases hl' : i + 1 = j
  · obtain ⟨t, rfl⟩ : ∃ t, i = 2 * t + 1 := ⟨i / 2, by omega⟩
    rw [hl', wc2_j, wc2_odd hj (by omega)]
    exact (incP2_ne' hj hj2 hf hr (t + 1)).symm
  obtain ⟨t, rfl | rfl⟩ : ∃ t, i = 2 * t ∨ i = 2 * t + 1 := ⟨i / 2, by omega⟩
  · rw [wc2_odd hj (by omega), wc2_even hj (by omega)]
    exact (pair_spec2 hj hj2 hf hr (by omega)).2.2.2.2.1.symm
  · rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, wc2_even hj (by omega), wc2_odd hj (by omega)]
    exact (pair_spec2 hj hj2 hf hr (t := t + 1) (by omega)).2.2.2.2.2

include hz in
theorem wr2_ne {i x : ℕ} (hi : i < j + 2) (hw : WA j i x) : fn x ≠ wc2 j fn B i := by
  have hx : x < j + 4 := hw.1
  have cs := cs2_spec hj hj2 hf hr
  by_cases hl : i = j + 1
  · subst hl
    rw [wc2_last]
    have hx' : x = 2 ∨ x = 3 ∨ x = 4 := by have := wa_cases hw; omega
    rcases hx' with rfl | rfl | rfl
    · exact cs.2.2.2.1.symm
    · exact cs.2.2.2.2.2.symm
    · rw [hz]; exact cs.2.2.2.1.symm
  by_cases hl' : i = j
  · subst hl'
    rw [wc2_j]
    have hx' : x = 4 ∨ x = 5 := by have := wa_cases hw; omega
    rcases hx' with rfl | rfl
    · rw [hz]; exact cs.2.1.symm
    · rw [hf 5 (by omega) (by unfold Foot2; omega)]; exact cs.1.symm
  obtain ⟨t, rfl | rfl⟩ : ∃ t, i = 2 * t ∨ i = 2 * t + 1 := ⟨i / 2, by omega⟩
  · have sp := pair_spec2 hj hj2 hf hr (t := t) (by omega)
    rw [wc2_even hj (by omega)]
    by_cases ht0 : t = 0
    · subst ht0
      have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by have := wa_cases hw; omega
      rcases hx' with rfl | rfl | rfl
      · have : aC j fn 0 = fn 0 := by simp [aC]
        rw [← this]; exact sp.2.1.symm
      · rw [hf 1 (by omega) (Or.inl rfl)]; exact sp.1.symm
      · have : incP2 j fn B 0 = fn 2 := rfl
        rw [← this]; exact sp.2.2.2.2.2.symm
    · have hx' : x = j + 5 - 2 * t ∨ x = j + 4 - 2 * t := by
        have := wa_cases hw; omega
      rcases hx' with h | h
      · rw [hf x hx (by unfold Foot2; omega)]; exact sp.1.symm
      · have : aC j fn t = fn x := by simp [aC, ht0, h]
        rw [← this]; exact sp.2.1.symm
  · have sp := pair_spec2 hj hj2 hf hr (t := t) (by omega)
    rw [wc2_odd hj (by omega)]
    have hx' : (t = 0 ∧ x = 0) ∨ (1 ≤ t ∧ x = j + 4 - 2 * t) ∨ x = j + 3 - 2 * t := by
      have := wa_cases hw; omega
    rcases hx' with ⟨rfl, rfl⟩ | ⟨ht, h⟩ | h
    · have : aC j fn 0 = fn 0 := by simp [aC]
      rw [← this]; exact sp.2.2.2.1.symm
    · have : aC j fn t = fn x := by simp [aC, show t ≠ 0 by omega, h]
      rw [← this]; exact sp.2.2.2.1.symm
    · rw [hf x hx (by unfold Foot2; omega)]; exact sp.2.2.1.symm

omit hj hj2 hf hr in
theorem colE2_ring {x : ℕ} (hx : x < j + 4) : colE2 j fn B x = fn x := by unfold colE2; rw [if_pos hx]

omit hj hj2 hf hr in
theorem colE2_hub : colE2 j fn B (j + 4 + (j + 2)) = B := by unfold colE2; rw [if_neg (by omega), if_pos rfl]

omit hj hj2 hf hr in
theorem colE2_wheel {i : ℕ} (hi : i < j + 2) : colE2 j fn B (j + 4 + i) = wc2 j fn B i := by
  unfold colE2; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

include hz in
theorem se2_ne {x y : ℕ} (h : SE j x y) : colE2 j fn B x ≠ colE2 j fn B y := by
  rcases h with ⟨hx, hy, he⟩ | ⟨i, hi, rfl, hw⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨rfl, ⟨i, hi, rfl⟩ | rfl⟩
  · rw [colE2_ring hx, colE2_ring hy]; exact hr x y hx hy he
  · rw [colE2_ring hw.1, colE2_wheel hi]; exact wr2_ne hj hj2 hf hz hr hi hw
  · rw [show j + 4 + i + 1 = j + 4 + (i + 1) by omega, colE2_wheel hi, colE2_wheel (by omega)]
    exact ww2_ne hj hj2 hf hr hi
  · rw [colE2_wheel hi, colE2_hub]; exact wc2_ne_B hj hj2 hf hr hi
  · rw [colE2_ring (by omega), colE2_hub]
    exact nonfoot2 hj hj2 hf hr (by omega) (by unfold Foot2; omega) (by omega)

include hz in
/-- **The extension is a proper coloring of the gap configuration (odd hub degree).** -/
theorem colE2_proper : Proper (cpE (pgProg j)) (colE2 j fn B) := by
  intro e he
  rw [cpE_pg] at he
  rcases pgE_sound j e he with h | h
  · exact se2_ne hj hj2 hf hz hr h
  · exact (se2_ne hj hj2 hf hz hr h).symm

include hz in
theorem ntf_pg2 : MW.NTf (pgProg j) (trace ((range (j + 4)).map fn)) := by
  refine ⟨colE2 j fn B, colE2_proper hj hj2 hf hz hr, ?_⟩
  rw [cprsize_pg]
  congr 1
  exact map_congr_left (fun x hx => (colE2_ring (by simpa using hx)).symm)

end

theorem ts_symm {j a b : ℕ} (h : TS j a b) : TS j b a := by
  rcases h with h | h
  · exact Or.inl (Or.symm h)
  · right; unfold ZpS at h ⊢; omega

theorem pgC_z (j : ℕ) : (2, 2 * j + 5) ∈ pgC j := by
  have : (2, j + 4 + j + 1) ∈ pgC j := by simp [pgC, pCTail]
  rwa [show j + 4 + j + 1 = 2 * j + 5 by omega] at this

theorem pgC_r4 (j : ℕ) (hj2 : 2 ≤ j) : (4, 2 * j + 5) ∈ pgC j := by
  simp only [pgC, mem_append]
  left; right
  have := mem_cMidF (j + 4) j (j + 4 - 1) 1 (j - 1) (by omega)
  rwa [show j + 4 - 1 - (j - 1) = 4 by omega, show j + 4 + 1 + (j - 1) + 1 = 2 * j + 5 by omega] at this

/-- **A coloring of the contracted map (two-part contract) gives a ring coloring with every
foot in the hub's color, `r_{j+1}` in the color of `z`, and adjacent ring names different.** -/
theorem pg_cc_ring2 (j : ℕ) (hj : j % 2 = 0) (hj2 : 2 ≤ j) {c : (cpmap (pgProg j)).Dart → Color}
    (hc : (cpmap (pgProg j)).map.CcColoring
      (listMask (cfcontractMask (cfPG2 j)) (ctrenum (pgProg j))) c) :
    ∃ g : ℕ → Color, (cpmap (pgProg j)).cpring.map c = (range (j + 4)).map g ∧
      (∀ x < j + 4, Foot2 x → g x = g (j + 4 + (j + 2))) ∧ g 4 = g 2 ∧
      (∀ x y, x < j + 4 → y < j + 4 → (x = y + 1 ∨ (x = 0 ∧ y = j + 3)) → g x ≠ g y) := by
  classical
  have hcfg : ConfigProg (pgProg j) := pg_isConfig j
  have hN : cprsize (pgProg j) + cpksize (pgProg j) = j + 4 + (j + 3) := by rw [cprsize_pg, cpksize_pg]
  have hLl : ((cpmap (pgProg j)).cpring ++ cpker (pgProg j)).length = j + 4 + (j + 3) := by
    rw [length_L hcfg, hN]
  let g : ℕ → Color := fun p => if h : p < j + 4 + (j + 3) then
    c (((cpmap (pgProg j)).cpring ++ cpker (pgProg j))[p]'(by rw [hLl]; exact h)) else 0
  have hg : ∀ p (hp : p < ((cpmap (pgProg j)).cpring ++ cpker (pgProg j)).length),
      c ((cpmap (pgProg j)).cpring ++ cpker (pgProg j))[p] = g p := by
    intro p hp; simp only [g, dif_pos (show p < j + 4 + (j + 3) by omega)]
  have hEq : ∀ a b, (a, b) ∈ pgC j → TS j a b → g a = g b := by
    intro a b hab hsp
    obtain ⟨i, hi, hget⟩ := mem_iff_getElem.mp hab
    have hgetD : (pgC j).getD i (0, 0) = (a, b) := by
      rw [getD_eq_getElem?_getD, getElem?_eq_getElem hi, hget]; rfl
    have hiCC : i ∈ pgCC2 j := mem_pgCC2.mpr ⟨hi, by rw [hgetD]; exact hsp⟩
    have hbit := (mask_pg2 j i).mpr hiCC
    have hlt : i < ctrmsize (pgProg j) := by rw [ctrmsize_pg]; exact hi
    obtain ⟨a', b', ha, hb, hab', ba, bb, hcab⟩ := ccColoring_band hcfg hc hlt hbit
    rw [hg a' ha, hg b' hb] at hcab
    rw [hLl] at ha hb
    rw [bandL_pg j hi ha, hgetD] at ba; rw [bandL_pg j hi hb, hgetD] at bb
    simp only at ba bb
    rcases ba with rfl | rfl <;> rcases bb with h2 | h2
    · exact absurd h2.symm hab'
    · rw [h2] at hcab; exact hcab
    · rw [h2] at hcab; exact hcab.symm
    · exact absurd h2.symm hab'
  have hEq' : ∀ a b, ((a, b) ∈ pgC j ∨ (b, a) ∈ pgC j) → TS j a b → g a = g b := by
    rintro a b (h | h) hsp
    · exact hEq a b h hsp
    · exact (hEq b a h (ts_symm hsp)).symm
  have hne : ∀ k p, k < j + 4 + (j + 3) → p < j + 4 + (j + 3) →
      ((adjRows (pgProg j)).getD k []).getD p false = true → ¬ TS j k p → g k ≠ g p := by
    intro k p hk hp hbit hns heq
    have hbit' : (adjRow (pgProg j) k).getD p false = true := by
      unfold adjRows at hbit; rw [hN, getD_map_range, if_pos hk] at hbit; exact hbit
    obtain ⟨i, hi, hmk, bk, bp⟩ := ccColoring_link hcfg hc (by rw [hN]; exact hk)
      (by rw [hN]; exact hp) hbit' (by rw [hg k (by omega), hg p (by omega)]; exact heq)
    have hiC := (mask_pg2 j i).mp hmk
    have hiL := (mem_pgCC2.mp hiC).1
    have hsp := (mem_pgCC2.mp hiC).2
    rw [bandL_pg j hiL hk] at bk; rw [bandL_pg j hiL hp] at bp
    apply hns
    rcases bk with h1 | h1 <;> rcases bp with h2 | h2
    · rw [h1, h2] at hbit
      exact absurd (rows_s j hbit) (fun hs => s_irrefl hs)
    · rw [h1, h2]; exact hsp
    · rw [h1, h2]; exact ts_symm hsp
    · rw [h1, h2] at hbit
      exact absurd (rows_s j hbit) (fun hs => s_irrefl hs)
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · have hR : (cpmap (pgProg j)).cpring.length = j + 4 := by rw [size_ring_cpmap, cprsize_pg]
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    have hi : i < ((cpmap (pgProg j)).cpring ++ cpker (pgProg j)).length := by
      rw [hLl]; simp at h2; omega
    rw [← hg i hi, getElem_append_left]
  · intro x hx hfx
    obtain ⟨t, ht, hft⟩ : ∃ t, 2 * t < j + 2 ∧ ft j (2 * t) = x := by
      unfold Foot2 at hfx
      rcases hfx with rfl | ⟨h5, he⟩
      · exact ⟨0, by omega, by simp [ft]⟩
      · refine ⟨(j + 5 - x) / 2, by omega, ?_⟩
        unfold ft; rw [if_neg (by omega)]; omega
    have hleg : TS j (j + 4 + 2 * t) (j + 4 + (j + 2)) :=
      Or.inl (Or.inr ⟨by omega, by omega, by simp, Or.inl rfl⟩)
    have hfoot : TS j x (j + 4 + 2 * t) :=
      Or.inl (Or.inl ⟨by omega, by omega, by simp, Or.inr ⟨hx, by simpa using hft.symm⟩⟩)
    rw [hEq' _ _ (Or.inl (hft ▸ pgC_foot j ht)) hfoot]
    exact hEq' _ _ (Or.symm (pgC_hub j ht)) hleg
  · rw [hEq 4 (2 * j + 5) (pgC_r4 j hj2) (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))]
    exact (hEq 2 (2 * j + 5) (pgC_z j) (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))).symm
  · intro x y hx hy he heq
    have hns : ¬ TS j x y := by unfold TS SpS SpE ZpS; omega
    rcases he with rfl | ⟨rfl, rfl⟩
    · have hbit := s_rows j (k := y + 1) (p := y) (by omega) (by omega) ((ring_pgE j (by omega) hx).symm)
      exact hne _ _ (by omega) (by omega) hbit hns heq
    · have hbit := s_rows j (k := 0) (p := j + 3) (by omega) (by omega)
        (Or.inr (by rw [pgE_eq]; simp))
      exact hne _ _ (by omega) (by omega) hbit hns heq

/-- **The coclosure condition for the two-part contract, odd hub degree: no Kempe change.** -/
theorem pg_hco2 (j : ℕ) (hj : j % 2 = 0) (hj2 : 2 ≤ j) : ∀ et : List Color,
    (cfmap (cfPG2 j)).map.CcRingTrace (cfcontract (cfPG2 j)) (cfring (cfPG2 j)).reverse et →
    KempeCoclosure ((cfmap (cfPG2 j)).map.RingTrace (cfring (cfPG2 j)).reverse) et := by
  intro et ⟨k, hk', het⟩
  change (cpmap (pgProg j)).map.CcColoring
    (listMask (cfcontractMask (cfPG2 j)) (ctrenum (pgProg j))) k at hk'
  change et = trace ((cpmap (pgProg j)).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (pgProg j)).map.RingTrace
    (cpmap (pgProg j)).cpring.reverse.reverse) et
  rw [List.reverse_reverse, het]
  obtain ⟨g, hmap, hf, hz, hr⟩ := pg_cc_ring2 j hj hj2 hk'
  erw [hmap]
  intro P' _ hP'
  exact ⟨_, ringTrace_of_NTf (pg_isConfig j) (ntf_pg2 hj hj2 hf hz hr), hP'⟩

/-- **A face of odd arity `j + 3 ≥ 5` whose neighbors, all but one, are `j + 2` consecutive
pentagons (the gap configuration) does not embed in a minimal counterexample.** -/
theorem not_embed_pg_odd_all (j : ℕ) (hj : j % 2 = 0) (hj2 : 2 ≤ j)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfPG2 j)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfPG2 j)).map Gm h
      {z | (cfmap (cfPG2 j)).map.Kernel (cfring (cfPG2 j)) z}) : False :=
  not_embed_pg2_of_coclosure hj hj2 (pg_hco2 j hj hj2) hmin hpre

end PG
end FourColor

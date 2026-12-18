import FourColorGeometry.PG.PGReducer
import FourColorGeometry.PG.PGExt
import FourColorGeometry.MW.MWCompat

/-! # Pentagon wheel with one gap: contract colorings, coclosure, and the theorem

A coloring of the contracted map gives a ring coloring with every foot in the hub's color
and adjacent ring names different.  For even hub degree (`j` odd) `ntf_pg` extends it, so the
coclosure condition holds with no Kempe change. -/

namespace FourColor
namespace PG

open _root_.List Hypermap StromquistPort MW

theorem bandL_pg (j : ℕ) {i p : ℕ} (hi : i < (pgC j).length) (hp : p < j + 4 + (j + 3)) :
    (bandL (pgProg j) i).getD p false = true ↔
      p = ((pgC j).getD i (0, 0)).1 ∨ p = ((pgC j).getD i (0, 0)).2 := by
  have hL := ctrmsize_pg j
  have hb := ctrband_eq_band (pgProg j) (range (j + 4)) (range' (j + 4) (j + 3))
    (singleMask (ctrmsize (pgProg j)) i) (RYH_pg j) (pg_isConfig j).2
    (by rw [← range_add_pg]; exact nodup_range) (by simp [cprsize_pg])
    (by simp [cpksize_pg]) (by rw [length_singleMask])
  rw [ctrE_pg j, hL] at hb
  rw [bandL, hL, hb]
  simp only [← map_append, ← range_add_pg]
  rw [getD_map_range, if_pos hp, band_single _ _ _ hi]
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h.symm

theorem mem_cMidF (R : ℕ) : ∀ (c q i k : ℕ), k < c → (q - k, R + i + k + 1) ∈ cMid R q i (replicate c false)
  | 0, _, _, _, h => absurd h (by omega)
  | c + 1, q, i, k, h => by
    rw [replicate_succ]
    rcases k with _ | k
    · simp [cMid]
    · have a := mem_cMidF R c (q - 1) (i + 1) k (by omega)
      simp only [cMid, mem_append]
      right
      rwa [show q - (k + 1) = q - 1 - k by omega, show R + i + (k + 1) + 1 = R + (i + 1) + k + 1 by omega]

theorem mem_cychz (hub R : ℕ) : ∀ i t, t < i → (hub, R + t) ∈ cychz hub R i
  | 0, _, h => absurd h (by omega)
  | i + 1, t, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · simp [cychz, mem_cychz hub R i t h']
    · simp [cychz]

/-- hub – wheel face, in the kernel edge list -/
theorem pgC_hub (j : ℕ) {i : ℕ} (hi : i < j + 2) :
    (j + 4 + (j + 2), j + 4 + i) ∈ pgC j ∨ (j + 4 + i, j + 4 + (j + 2)) ∈ pgC j := by
  simp only [pgC, pCTail, mem_append]
  by_cases h1 : i = j + 1
  · subst h1; right; right; left; simp; omega
  by_cases h0 : i = j
  · subst h0; right; right; left; simp; omega
  · left; right; right
    have := mem_cychz (j + 4 + j + 2) (j + 4) j i (by omega)
    rw [show j + 4 + j + 2 = j + 4 + (j + 2) by omega] at this; exact this

/-- leg – foot, in the kernel edge list -/
theorem pgC_foot (j : ℕ) {t : ℕ} (ht : 2 * t < j + 2) :
    (ft j (2 * t), j + 4 + 2 * t) ∈ pgC j := by
  simp only [pgC, mem_append]
  by_cases h0 : t = 0
  · subst h0; left; left; simp [ft]
  · left; right
    have := mem_cMidF (j + 4) j (j + 4 - 1) 1 (2 * t - 2) (by omega)
    have e : ft j (2 * t) = j + 4 - 1 - (2 * t - 2) := by unfold ft; rw [if_neg (by omega)]; omega
    rw [e, show j + 4 + 2 * t = j + 4 + 1 + (2 * t - 2) + 1 by omega]; exact this

theorem ring_pgE (j : ℕ) {y : ℕ} (h1 : 1 ≤ y) (h2 : y < j + 4) :
    (y, y - 1) ∈ pgE j ∨ (y - 1, y) ∈ pgE j := by
  by_cases h4 : 4 ≤ y
  · exact Or.inl (pg_mid_edges j h4 h2).1
  · rw [pgE_eq]
    rcases (show y = 1 ∨ y = 2 ∨ y = 3 by omega) with rfl | rfl | rfl
    · left; simp
    · right; simp
    · left; simp only [mem_append, pTail]; right; simp

/-- **A coloring of the contracted map gives a ring coloring with every foot in the hub's
color and adjacent ring names different.** -/
theorem pg_cc_ring (j : ℕ) (hj : j % 2 = 1) {c : (cpmap (pgProg j)).Dart → Color}
    (hc : (cpmap (pgProg j)).map.CcColoring
      (listMask (cfcontractMask (cfPG j)) (ctrenum (pgProg j))) c) :
    ∃ g : ℕ → Color, (cpmap (pgProg j)).cpring.map c = (range (j + 4)).map g ∧
      (∀ x < j + 4, Foot x → g x = g (j + 4 + (j + 2))) ∧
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
  have hEq : ∀ a b, (a, b) ∈ pgC j → SpS j a b → g a = g b := by
    intro a b hab hsp
    obtain ⟨i, hi, hget⟩ := mem_iff_getElem.mp hab
    have hgetD : (pgC j).getD i (0, 0) = (a, b) := by
      rw [getD_eq_getElem?_getD, getElem?_eq_getElem hi, hget]; rfl
    have hiCC : i ∈ pgCC j := mem_pgCC.mpr ⟨hi, by rw [hgetD]; exact hsp⟩
    have hbit := (mask_pg j i).mpr hiCC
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
  have hEq' : ∀ a b, ((a, b) ∈ pgC j ∨ (b, a) ∈ pgC j) → SpS j a b → g a = g b := by
    rintro a b (h | h) hsp
    · exact hEq a b h hsp
    · exact (hEq b a h (Or.symm hsp)).symm
  have hne : ∀ k p, k < j + 4 + (j + 3) → p < j + 4 + (j + 3) →
      ((adjRows (pgProg j)).getD k []).getD p false = true → ¬ SpS j k p → g k ≠ g p := by
    intro k p hk hp hbit hns heq
    have hbit' : (adjRow (pgProg j) k).getD p false = true := by
      unfold adjRows at hbit; rw [hN, getD_map_range, if_pos hk] at hbit; exact hbit
    obtain ⟨i, hi, hmk, bk, bp⟩ := ccColoring_link hcfg hc (by rw [hN]; exact hk)
      (by rw [hN]; exact hp) hbit' (by rw [hg k (by omega), hg p (by omega)]; exact heq)
    have hiC := (mask_pg j i).mp hmk
    have hiL := (mem_pgCC.mp hiC).1
    have hsp := (mem_pgCC.mp hiC).2
    rw [bandL_pg j hiL hk] at bk; rw [bandL_pg j hiL hp] at bp
    apply hns
    rcases bk with h1 | h1 <;> rcases bp with h2 | h2
    · rw [h1, h2] at hbit
      exact absurd (rows_s j hbit) (fun hs => s_irrefl hs)
    · rw [h1, h2]; exact hsp
    · rw [h1, h2]; exact Or.symm hsp
    · rw [h1, h2] at hbit
      exact absurd (rows_s j hbit) (fun hs => s_irrefl hs)
  refine ⟨g, ?_, ?_, ?_⟩
  · have hR : (cpmap (pgProg j)).cpring.length = j + 4 := by rw [size_ring_cpmap, cprsize_pg]
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    have hi : i < ((cpmap (pgProg j)).cpring ++ cpker (pgProg j)).length := by
      rw [hLl]; simp at h2; omega
    rw [← hg i hi, getElem_append_left]
  · intro x hx hfx
    -- the leg of the foot `x`
    obtain ⟨t, ht, hft⟩ : ∃ t, 2 * t < j + 2 ∧ ft j (2 * t) = x := by
      unfold Foot at hfx
      rcases hfx with rfl | ⟨h4, he⟩
      · exact ⟨0, by omega, by simp [ft]⟩
      · refine ⟨(j + 5 - x) / 2, by omega, ?_⟩
        unfold ft; rw [if_neg (by omega)]; omega
    have hleg : SpS j (j + 4 + 2 * t) (j + 4 + (j + 2)) :=
      Or.inr ⟨by omega, by omega, by simp, Or.inl rfl⟩
    have hfoot : SpS j x (j + 4 + 2 * t) :=
      Or.inl ⟨by omega, by omega, by simp, Or.inr ⟨hx, by simpa using hft.symm⟩⟩
    rw [hEq' _ _ (Or.inl (hft ▸ pgC_foot j ht)) hfoot]
    exact hEq' _ _ (Or.symm (pgC_hub j ht)) hleg
  · intro x y hx hy he heq
    have hns : ¬ SpS j x y := by unfold SpS SpE; omega
    rcases he with rfl | ⟨rfl, rfl⟩
    · have hbit := s_rows j (k := y + 1) (p := y) (by omega) (by omega) ((ring_pgE j (by omega) hx).symm)
      exact hne _ _ (by omega) (by omega) hbit hns heq
    · have hbit := s_rows j (k := 0) (p := j + 3) (by omega) (by omega)
        (Or.inr (by rw [pgE_eq]; simp))
      exact hne _ _ (by omega) (by omega) hbit hns heq

/-- **The coclosure condition for the spider contract, even hub degree: no Kempe change.** -/
theorem pg_hco (j : ℕ) (hj : j % 2 = 1) : ∀ et : List Color,
    (cfmap (cfPG j)).map.CcRingTrace (cfcontract (cfPG j)) (cfring (cfPG j)).reverse et →
    KempeCoclosure ((cfmap (cfPG j)).map.RingTrace (cfring (cfPG j)).reverse) et := by
  intro et ⟨k, hk', het⟩
  change (cpmap (pgProg j)).map.CcColoring
    (listMask (cfcontractMask (cfPG j)) (ctrenum (pgProg j))) k at hk'
  change et = trace ((cpmap (pgProg j)).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (pgProg j)).map.RingTrace
    (cpmap (pgProg j)).cpring.reverse.reverse) et
  rw [List.reverse_reverse, het]
  obtain ⟨g, hmap, hf, hr⟩ := pg_cc_ring j hj hk'
  erw [hmap]
  intro P' _ hP'
  exact ⟨_, ringTrace_of_NTf (pg_isConfig j) (ntf_pg hj hf hr), hP'⟩

/-- **A face of even arity `j + 3` whose neighbors, all but one, are `j + 2` consecutive
pentagons (the gap configuration) does not embed in a minimal counterexample.** -/
theorem not_embed_pg (j : ℕ) (hj : j % 2 = 1)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfPG j)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfPG j)).map Gm h
      {z | (cfmap (cfPG j)).map.Kernel (cfring (cfPG j)) z}) : False :=
  not_embed_pg_of_coclosure j (pg_hco j hj) hmin hpre

end PG
end FourColor

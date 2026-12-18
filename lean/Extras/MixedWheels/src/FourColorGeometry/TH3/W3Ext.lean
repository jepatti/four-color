import FourColorGeometry.TH3.W3Word
import FourColorGeometry.TH3.W3G0
import FourColorGeometry.TH2.T2Main

/-! # The wheel `6 5 6 5^(2k)`: an extending frame word gives a ring trace of the map

Frame word `w` (length `R = 2k + 5`) in the ring's name order from name 3 (`c_{2k+1}`): the ring color of
position `p` is `w[R - 1 - p]`.  From `W3.ExtW w` (the extension automaton's run) we color the wheel:
`C = w_0` with `g`, the pentagon `w_j` (`1 ≤ j ≤ 2k`) with `q (2k - j)`, `A = w_{2k+1}` with `a`, `P = w_{2k+2}`
with `p`, the hub with `h`, and check `MW.proper_of`. -/

namespace FourColor
namespace TH3

open _root_.List MW Color StromquistPort Hypermap Sym.W3

/-- index form of a pentagon run -/
theorem pRun_idx {h p : Color} : ∀ {x : Color} {u : List Color}, PRun h p x u →
    ∃ (q : ℕ → Color) (g : Color), q 0 = x ∧ 3 ≤ u.length ∧
      (∀ i, i + 3 < u.length → u.getD i c0 ≠ q i ∧ q (i + 1) ≠ h ∧ q (i + 1) ≠ q i ∧
        q (i + 1) ≠ u.getD i c0) ∧
      u.getD (u.length - 3) c0 ≠ q (u.length - 3) ∧ g ≠ h ∧ g ≠ q (u.length - 3) ∧
      g ≠ u.getD (u.length - 3) c0 ∧ g ≠ p ∧ u.getD (u.length - 2) c0 ≠ g ∧
      u.getD (u.length - 1) c0 ≠ g ∧ u.getD (u.length - 1) c0 ≠ p
  | x, _, .fin (c := c) (g := g) (a := a) (b := b) h1 h2 h3 h4 h5 h6 h7 h8 =>
    ⟨fun _ => x, g, rfl, by simp, fun i hi => by simp at hi, by simpa using h1, h2, h3, by simpa using h4, h5,
      by simpa using h6, by simpa using h7, by simpa using h8⟩
  | x, _, .cons (c := c) (y := y) (u := u) h1 h2 h3 h4 H => by
    obtain ⟨q, g, hq0, hl, hstep, e1, e2, e3, e4, e5, e6, e7, e8⟩ := pRun_idx H
    refine ⟨fun i => if i = 0 then x else q (i - 1), g, by simp, by simp; omega, ?_, ?_, e2, ?_, ?_, e5, ?_, ?_, ?_⟩
    · intro i hi
      simp only [length_cons] at hi
      rcases i with _ | i
      · simp only [getD_cons_zero, if_true, show (0 + 1 = 0) = False by simp, if_false, Nat.add_sub_cancel]
        rw [hq0]; exact ⟨h1, h2, h3, h4⟩
      · simp only [getD_cons_succ, show (i + 1 = 0) = False by simp, show (i + 1 + 1 = 0) = False by simp,
          if_false, Nat.add_sub_cancel]
        exact hstep i (by omega)
    · simp only [length_cons, show u.length + 1 - 3 = u.length - 3 + 1 by omega, getD_cons_succ,
        show (u.length - 3 + 1 = 0) = False by simp, if_false, Nat.add_sub_cancel]
      exact e1
    · simp only [length_cons, show u.length + 1 - 3 = u.length - 3 + 1 by omega,
        show (u.length - 3 + 1 = 0) = False by simp, if_false, Nat.add_sub_cancel]
      exact e3
    · simp only [length_cons, show u.length + 1 - 3 = u.length - 3 + 1 by omega, getD_cons_succ]; exact e4
    · simp only [length_cons, show u.length + 1 - 2 = u.length - 2 + 1 by omega, getD_cons_succ]; exact e6
    · simp only [length_cons, show u.length + 1 - 1 = u.length - 1 + 1 by omega, getD_cons_succ]; exact e7
    · simp only [length_cons, show u.length + 1 - 1 = u.length - 1 + 1 by omega, getD_cons_succ]; exact e8


variable (k : ℕ)

theorem getD3 (pa s1 : Color) (u : List Color) (i : ℕ) :
    (c0 :: pa :: s1 :: u).getD (i + 3) c0 = u.getD i c0 := by simp

/-- **An extending frame word gives a ring trace** (in the ring's name order, `w.rotate (2k + 2)`). -/
theorem w3_ext_ring (hk : 2 ≤ k) {w : List Color} (hl : w.length = 2 * k + 5)
    (hp : ∀ i, i + 1 < 2 * k + 5 → w.getD i c0 ≠ w.getD (i + 1) c0) (hw : w.getD (2 * k + 4) c0 ≠ w.getD 0 c0)
    (hext : ExtW w) :
    (cpmap (mwProg (w3Mid k) false)).map.RingTrace (cpmap (mwProg (w3Mid k) false)).cpring
      (trace (w.rotate (2 * k + 2))) := by
  obtain ⟨h, p, a, x, pa, s1, u, rfl, a1, a2, b1, b2, b3, b4, d1, d2, d3, d4, hPR⟩ := hext
  obtain ⟨q, g, hq0, hu3, hstep, e1, e2, e3, e4, e5, e6, e7, e8⟩ := pRun_idx hPR
  have hul : u.length = 2 * k + 2 := by simp at hl; omega
  rw [hul] at e1 e3 e4 e6 e7 e8 hstep
  simp only [show 2 * k + 2 - 3 = 2 * k - 1 by omega, show 2 * k + 2 - 2 = 2 * k by omega,
    show 2 * k + 2 - 1 = 2 * k + 1 by omega] at e1 e3 e4 e6 e7 e8
  have hR := rq_w3 k
  have hL := w3Mid_len k
  set wd : ℕ → Color := fun i => (c0 :: pa :: s1 :: u).getD i c0 with hwd
  have w0 : wd 0 = c0 := rfl
  have w1 : wd 1 = pa := rfl
  have w2 : wd 2 = s1 := rfl
  have w3 : ∀ i, wd (i + 3) = u.getD i c0 := fun i => getD3 pa s1 u i
  let f : ℕ → Color := fun pos => wd (2 * k + 4 - pos)
  let col : ℕ → Color := fun j =>
    if j = 0 then g else if j ≤ 2 * k then q (2 * k - j) else if j = 2 * k + 1 then a else p
  have cC : col 0 = g := by simp only [col]; split_ifs <;> first | rfl | omega
  have cQ : ∀ j, 1 ≤ j → j ≤ 2 * k → col j = q (2 * k - j) := by
    intro j h1 h2; simp only [col]; split_ifs <;> first | rfl | omega
  have cA : col (2 * k + 1) = a := by
    show (if 2 * k + 1 = 0 then g else if 2 * k + 1 ≤ 2 * k then q (2 * k - (2 * k + 1))
      else if 2 * k + 1 = 2 * k + 1 then a else p) = a
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have cP : col (2 * k + 2) = p := by
    show (if 2 * k + 2 = 0 then g else if 2 * k + 2 ≤ 2 * k then q (2 * k - (2 * k + 2))
      else if 2 * k + 2 = 2 * k + 1 then a else p) = p
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have qh : ∀ t, t ≤ 2 * k - 1 → q t ≠ h := by
    intro t ht
    rcases t with _ | t
    · rw [hq0]; exact d2
    · exact (hstep t (by omega)).2.1
  have hP : Proper (cpE (mwProg (w3Mid k) false)) (gx (rq (w3Mid k) false + 1) ((w3Mid k).length + 2) f col h) := by
    apply proper_of (w3Mid_ne k)
    · intro pos hpos
      rw [hR] at hpos
      simp only [f]
      have := hp (2 * k + 4 - (pos + 1)) (by omega)
      rw [show 2 * k + 4 - (pos + 1) + 1 = 2 * k + 4 - pos by omega] at this
      exact this.symm
    · simp only [f, hR, Nat.sub_self, Nat.sub_zero]
      exact (hw.symm)
    · rw [cC]; simp only [f]
      refine ⟨?_, ?_, ?_⟩
      · rw [show 2 * k + 4 - 0 = (2 * k + 1) + 3 by omega, w3]; exact e7.symm
      · rw [show 2 * k + 4 - 1 = (2 * k) + 3 by omega, w3]; exact e6.symm
      · rw [show 2 * k + 4 - 2 = (2 * k - 1) + 3 by omega, w3]; exact e4
    · intro i h1 hi q' hlo hhi
      rw [hL] at hi
      rw [sp_w3 k _ (by omega)] at hlo hhi
      rw [hR]
      by_cases hiP : i ≤ 2 * k
      · rw [if_pos (by omega)] at hlo; rw [if_pos hiP] at hhi
        have hcol : col i = q (2 * k - i) := by simp only [col]; split_ifs <;> first | rfl | omega
        rw [hcol]
        have hfw : MW.fw (2 * k + 4 + 1) f q' = wd (2 * k + 4 - q') := by
          unfold MW.fw; rw [if_neg (by omega)]
        rw [hfw]
        rcases (show q' = i + 1 ∨ q' = i + 2 by omega) with rfl | rfl
        · rw [show 2 * k + 4 - (i + 1) = (2 * k - i) + 3 by omega, w3]
          by_cases hi2 : 2 ≤ i
          · exact (hstep (2 * k - i) (by omega)).1.symm
          · rw [show 2 * k - i = 2 * k - 1 by omega]; exact e1.symm
        · by_cases hi2 : i = 2 * k
          · subst hi2; rw [show 2 * k + 4 - (2 * k + 2) = 2 by omega, w2, Nat.sub_self, hq0]; exact d4
          · rw [show 2 * k + 4 - (i + 2) = (2 * k - i - 1) + 3 by omega, w3]
            have := (hstep (2 * k - i - 1) (by omega)).2.2.2
            rwa [show 2 * k - i - 1 + 1 = 2 * k - i by omega] at this
      · by_cases hiA : i = 2 * k + 1
        · subst hiA
          rw [if_pos (show 2 * k + 1 - 1 ≤ 2 * k by omega)] at hlo
          rw [if_neg (show ¬ (2 * k + 1 ≤ 2 * k) by omega)] at hhi
          have hcol := cA
          rw [hcol]
          have hfw : MW.fw (2 * k + 4 + 1) f q' = wd (2 * k + 4 - q') := by
            unfold MW.fw; rw [if_neg (by omega)]
          rw [hfw]
          rcases (show q' = 2 * k + 2 ∨ q' = 2 * k + 3 ∨ q' = 2 * k + 4 by omega) with rfl | rfl | rfl
          · rw [show 2 * k + 4 - (2 * k + 2) = 2 by omega, w2]; exact fun e => d1 e.symm
          · rw [show 2 * k + 4 - (2 * k + 3) = 1 by omega, w1]; exact b4
          · rw [show 2 * k + 4 - (2 * k + 4) = 0 by omega, w0]; exact b3
        · have hiP' : i = 2 * k + 2 := by omega
          subst hiP'
          rw [if_neg (show ¬ (2 * k + 2 - 1 ≤ 2 * k) by omega)] at hlo
          rw [if_neg (show ¬ (2 * k + 2 ≤ 2 * k) by omega)] at hhi
          have hcol := cP
          rw [hcol]
          rcases (show q' = 2 * k + 4 ∨ q' = 2 * k + 5 by omega) with rfl | rfl
          · unfold MW.fw; rw [if_neg (by omega)]; simp only [f, Nat.sub_self]; rw [w0]; exact a2
          · unfold MW.fw; rw [if_pos (by omega)]; simp only [f, Nat.sub_zero]
            rw [show 2 * k + 4 = (2 * k + 1) + 3 by omega, w3]; exact e8.symm
    · intro i hi
      rw [hL] at hi
      by_cases h0 : i = 0
      · subst h0; rw [cC, cQ 1 (le_refl _) (by omega), show 2 * k - 1 = 2 * k - 1 from rfl]; exact e3
      by_cases hiP : i + 1 ≤ 2 * k
      · rw [cQ i (by omega) (by omega), cQ (i + 1) (by omega) hiP]
        have := (hstep (2 * k - i - 1) (by omega)).2.2.1
        rw [show 2 * k - i - 1 + 1 = 2 * k - i by omega] at this
        rw [show 2 * k - (i + 1) = 2 * k - i - 1 by omega]; exact this
      by_cases hiA : i = 2 * k
      · subst hiA; rw [cQ (2 * k) (by omega) (le_refl _), cA, Nat.sub_self, hq0]; exact d3
      · have : i = 2 * k + 1 := by omega
        subst this; rw [cA, cP]; exact b2
    · rw [hL, cP, cC]; exact e5.symm
    · intro i hi
      rw [hL] at hi
      by_cases h0 : i = 0
      · subst h0; rw [cC]; exact e2.symm
      by_cases hiP : i ≤ 2 * k
      · rw [cQ i (by omega) hiP]; exact (qh _ (by omega)).symm
      by_cases hiA : i = 2 * k + 1
      · subst hiA; rw [cA]; exact b1.symm
      · rw [show i = 2 * k + 2 by omega, cP]; exact a1.symm
  have hN := ntf_of_ext hP
  have hlist : (range (rq (w3Mid k) false + 1)).map (fun x => f (posn (rq (w3Mid k) false + 1) x)) =
      (c0 :: pa :: s1 :: u).rotate (2 * k + 2) := by
    rw [hR]
    apply ext_getElem (by simp only [length_map, length_range, length_rotate, hl])
    intro i h1 h2
    simp only [length_map, length_range] at h1
    rw [getElem_map, getElem_range, getElem_rotate, getElem_eq_getD c0]
    have hi : i < 2 * k + 5 := by simp at h1; omega
    simp only [f, hwd, posn]
    congr 1
    rw [hl]
    by_cases hi2 : i ≤ 2
    · rw [if_pos hi2, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [if_neg hi2, show i + (2 * k + 2) = (i - 3) + (2 * k + 5) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hlist] at hN
  exact ringTrace_of_NTf (mw_isConfig _ _ (w3Mid_ne k)) hN

end TH3
end FourColor

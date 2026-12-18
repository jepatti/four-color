import FourColorGeometry.SymT.A9Auto
import FourColorGeometry.MW.MWName

/-!
# From an accepting run of the universal wheel trace automaton to a ring trace

`ring_of_runGT`: if the trace automaton `G` carries sound labels for the universal wheel automaton
(`LabOK` with `ustepB`, `uaccB`), every accepting run of `G` on a tagged trace whose tags are those of
the wheel `(mid, last)` is, read backwards and rotated, a ring trace of the wheel configuration
(port `cpring` order = MW name order).
-/

namespace FourColor
namespace SymT

open _root_.List Color MW FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse

variable {mid : List Bool} {last : Bool}

theorem ustepB_none (s : Option US) (c : Color) (t : Bool) : ustepB s c t none = false := by
  cases s <;> rfl

/-- position list read in name order -/
theorem names_eq_rev (R : ℕ) (hR : 3 ≤ R) (x : ℕ → Color) :
    (range R).map (fun y => x (posn R y)) = ((range R).map x).reverse.rotate (R - 3) := by
  apply ext_getElem (by simp)
  intro i h1 h2
  simp only [length_map, length_range] at h1
  rw [getElem_map, getElem_range, getElem_rotate, getElem_reverse, getElem_map, getElem_range]
  simp only [length_reverse, length_map, length_range]
  congr 1
  unfold posn
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show i + (R - 3) = (i - 3) + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- the trace of a position coloring -/
theorem trace_range (R : ℕ) (hR : 1 ≤ R) (x : ℕ → Color) :
    trace ((range R).map x) = (range R).map (fun k => x k + (if k + 1 = R then x 0 else x (k + 1))) := by
  rw [trace_eq_zipWith]
  apply ext_getElem (by simp)
  intro k h1 h2
  simp only [length_zipWith, length_map, length_range, length_rotate, Nat.min_self] at h1
  simp only [getElem_zipWith, getElem_rotate, getElem_map, getElem_range, length_map, length_range]
  congr 1
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem letters_ne_zero {G : GT} (hG0 : ∀ t, G c0 t = .nil) {ls : List TL} {i j : ℕ} (hr : RunGT G i ls j) :
    ∀ k (hk : k < ls.length), ls[k].1 ≠ c0 := by
  obtain ⟨st, -, -, hs⟩ := seq_of_runGT hr
  intro k hk he
  have := hs k hk
  rw [he, hG0] at this
  obtain ⟨cs, hm, -⟩ := ST.mem_rows_of_mem this
  simp [ST.rows] at hm

theorem add_eq_zero_C : ∀ a b : Color, a + b = c0 → a = b := by decide

/-- **An accepting run of the universal wheel trace automaton is a ring trace (read backwards).** -/
theorem ring_of_runGT {G : GT} {Gs : List ℕ} {Gf : ℕ} {lab : ℕ → Option US × Color}
    (hL : LabOK none (fun s c t s' => ustepB s c t s' = true) (fun s => uaccB s = true) G Gs Gf lab)
    (hG0 : ∀ t, G c0 t = .nil) (hm : mid ≠ []) {ls : List TL} {i : ℕ} (hi : i ∈ Gs)
    (hr : RunGT G i ls Gf) (hlen : ls.length = rq mid last + 1)
    (htag : ∀ k (hk : k < ls.length), k + 1 < ls.length → ls[k].2 = (tagsOf mid last).getD (k + 1) false) :
    (cpmap (mwProg mid last)).map.RingTrace (cpmap (mwProg mid last)).cpring
      ((ls.map Prod.fst).reverse.rotate (rq mid last - 1)) := by
  have hRge := rq_ge mid last
  set R := rq mid last + 1 with hR
  have hne : ls ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  obtain ⟨x, hx0, hlet, -, σ, hσ0, hσ, hacc⟩ := color_run_of_runGT hL hi hr hne
  rw [hlen] at hσ hacc
  have hlet' : ∀ k (hk : k < R), (ls[k]'(by omega)).1 = x k + (if k + 1 = R then x 0 else x (k + 1)) := by
    intro k hk
    have := hlet k (by omega)
    simp only [hlen] at this
    exact this
  have hnz : ∀ k (hk : k < R), (ls[k]'(by omega)).1 ≠ c0 := fun k hk => letters_ne_zero hG0 hr k (by omega)
  -- proper ring
  have hring : ∀ p, p + 1 < R → x p ≠ x (p + 1) := by
    intro p hp he
    have := hlet' p (by omega)
    rw [if_neg (by omega), he, Color.add_self] at this
    exact hnz p (by omega) this
  have hwrap : x (rq mid last) ≠ x 0 := by
    intro he
    have := hlet' (rq mid last) (by omega)
    rw [if_pos (by omega), he, Color.add_self] at this
    exact hnz _ (by omega) this
  -- the state sequence
  have hsome : ∀ p, 1 ≤ p → p ≤ R → ∃ s, σ p = some s := by
    intro p h1 h2
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have := hσ q (by omega)
    cases hq : σ (q + 1) with
    | none => rw [hq, ustepB_none] at this; exact absurd this (by decide)
    | some s => exact ⟨s, rfl⟩
  let σ' : ℕ → US := fun p => (σ p).getD ⟨c0, c0, c0, c0, false⟩
  have hσ' : ∀ p, 1 ≤ p → p ≤ R → σ p = some (σ' p) := by
    intro p h1 h2
    obtain ⟨s, hs⟩ := hsome p h1 h2
    simp only [σ', hs, Option.getD_some]
  -- first step
  have h1 := hσ 0 (by omega)
  rw [hσ0, hσ' 1 (le_refl _) (by omega)] at h1
  simp only [ustepB, if_pos, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
  obtain ⟨-, hk0, hff, hnp, hfh, hfx⟩ := h1
  have hs1 : σ' 1 = ⟨(σ' 1).h, (σ' 1).f0, x 0, (σ' 1).f0, false⟩ := by
    rcases hq : σ' 1 with ⟨a1, a2, a3, a4, a5⟩
    rw [hq] at hk0 hff hnp
    simp only at hk0 hff hnp ⊢
    rw [hk0, hff, hnp]
  have htg : ∀ p, 1 ≤ p → p < R →
      (if p = 0 then false else (ls.getD (p - 1) (c0, false)).2) = (tagsOf mid last).getD p false := by
    intro p h1 h2
    rw [if_neg (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    have := htag (p - 1) (by omega) (by omega)
    rw [show p - 1 + 1 = p by omega] at this
    exact this
  have hst : ∀ p, 1 ≤ p → p < rq mid last + 1 →
      UStepP (σ' p) (x p) ((tagsOf mid last).getD p false) (σ' (p + 1)) := by
    intro p h1 h2
    have := hσ p h2
    simp only at this
    rw [hσ' p h1 (by omega), hσ' (p + 1) (by omega) (by omega), htg p h1 h2] at this
    simpa [ustepB] using this
  have hacc' : UAccP (σ' (rq mid last + 1)) := by
    have := hacc
    rw [hσ' R (by omega) (le_refl _)] at this
    simpa [uaccB] using this
  obtain ⟨col, hw0, hwi, hww, hwr, hhub⟩ := wheel_ext_of_run hs1 hfh hfx hst hacc'
  have hP := proper_of hm hring hwrap hw0 hwi hww hwr hhub
  have hN := ntf_of_ext hP
  have hRT := ringTrace_of_NTf (mw_isConfig mid last hm) hN
  convert hRT using 1
  rw [names_eq_rev R (by omega), trace_rotate, trace_reverse, rotate_rotate,
    show 1 + (R - 3) = rq mid last - 1 by omega, trace_range R (by omega)]
  congr 2
  apply ext_getElem (by simp [hlen])
  intro k h1 h2
  rw [getElem_map, getElem_map, getElem_range]
  exact hlet' k (by simpa [hlen] using h1)

end SymT
end FourColor

import FourColorGeometry.TH2.T2Good
import FourColorGeometry.PG.PGExt

/-! # The odd-hub two-hexagon wheel `6 5^(2α) 6 5^(2β+3)`: the extension, no Kempe change

Positions `0 … R-1`, `R = 2α + 2β + 7` (`fw` reads position `R` as `0`).  Given ring colors `f`
with every foot position in the hub color `B = f 0` (even positions `≤ 2α+2`, odd positions in
`[2α+7, 2α+2β+5]`), the chain ends equal (`f (2α+6) = f (2α+3) = z`) and adjacent positions
different: with `Y = f (2α+4)`, `X = f (2α+5)`, color `S = w_{2α+1}` and `w_{2α+4}` with
`s = X` if `Y = B`, else the fourth color of `B, Y, z`; `w_{2α+2}` with `z`; `w_{2α+3}` with
`B + z + s`; `M = w_0` with `m ∉ {B, f 1, s}`; and the two pentagon-pair chains by `PG.nxt`. -/

namespace FourColor
namespace TH2

open _root_.List MW Color StromquistPort Hypermap

variable (α β : ℕ) (f : ℕ → Color)

def sc : Color :=
  if f (2 * α + 4) = f 0 then f (2 * α + 5) else f 0 + f (2 * α + 4) + f (2 * α + 3)

def tc : Color := f 0 + f (2 * α + 3) + sc α f

def mc : Color := PG.firstNot [f 0, f 1, sc α f]

def inc1 : ℕ → Color
  | 0 => mc α f
  | t + 1 => (PG.nxt (f 0) (f (2 * t + 3)) (inc1 t) (sc α f)).2

def inc2 : ℕ → Color
  | 0 => sc α f
  | t + 1 => (PG.nxt (f 0) (f (2 * α + 8 + 2 * t)) (inc2 t) (mc α f)).2

def pr1 (t : ℕ) : Color × Color := PG.nxt (f 0) (f (2 * t + 3)) (inc1 α f t) (sc α f)

def pr2 (t : ℕ) : Color × Color := PG.nxt (f 0) (f (2 * α + 8 + 2 * t)) (inc2 α f t) (mc α f)

/-- **the wheel colors** -/
def colU (i : ℕ) : Color :=
  if i = 0 then mc α f
  else if i ≤ 2 * α then (if i % 2 = 1 then (pr1 α f ((i - 1) / 2)).1 else (pr1 α f ((i - 1) / 2)).2)
  else if i = 2 * α + 1 then sc α f
  else if i = 2 * α + 2 then f (2 * α + 3)
  else if i = 2 * α + 3 then tc α f
  else if i = 2 * α + 4 then sc α f
  else if (i - (2 * α + 5)) % 2 = 0 then (pr2 α f ((i - (2 * α + 5)) / 2)).1
  else (pr2 α f ((i - (2 * α + 5)) / 2)).2

/-! ### Evaluation -/

theorem colU_zero : colU α f 0 = mc α f := by simp [colU]

theorem colU_p1a {t : ℕ} (ht : t < α) : colU α f (2 * t + 1) = (pr1 α f t).1 := by
  unfold colU; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]; congr 2; omega

theorem colU_p1b {t : ℕ} (ht : t < α) : colU α f (2 * t + 2) = (pr1 α f t).2 := by
  unfold colU; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]; congr 2; omega

theorem colU_S : colU α f (2 * α + 1) = sc α f := by
  unfold colU; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem colU_z : colU α f (2 * α + 2) = f (2 * α + 3) := by
  unfold colU; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem colU_t : colU α f (2 * α + 3) = tc α f := by
  unfold colU; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem colU_s2 : colU α f (2 * α + 4) = sc α f := by
  unfold colU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos rfl]

theorem colU_p2a (t : ℕ) : colU α f (2 * α + 5 + 2 * t) = (pr2 α f t).1 := by
  unfold colU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]
  congr 2; omega

theorem colU_p2b (t : ℕ) : colU α f (2 * α + 6 + 2 * t) = (pr2 α f t).2 := by
  unfold colU
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega)]
  congr 2; omega

theorem idx_cases (i : ℕ) :
    i = 0 ∨ (∃ t < α, i = 2 * t + 1) ∨ (∃ t < α, i = 2 * t + 2) ∨ i = 2 * α + 1 ∨ i = 2 * α + 2 ∨
      i = 2 * α + 3 ∨ i = 2 * α + 4 ∨ (∃ t, i = 2 * α + 5 + 2 * t) ∨ (∃ t, i = 2 * α + 6 + 2 * t) := by
  by_cases h0 : i = 0; · exact Or.inl h0
  by_cases h1 : i ≤ 2 * α
  · rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr (Or.inr (Or.inl ⟨k - 1, by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨k, by omega, by omega⟩)
  by_cases h2 : i ≤ 2 * α + 4; · omega
  rcases Nat.even_or_odd (i - (2 * α + 5)) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, by omega⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by omega⟩)))))))

/-! ### Color facts -/

/-- the segment `S, w_{2α+2}, w_{2α+3}, w_{2α+4}` -/
theorem seg_props (hzB : f (2 * α + 3) ≠ f 0) (hYz : f (2 * α + 4) ≠ f (2 * α + 3))
    (hXY : f (2 * α + 5) ≠ f (2 * α + 4)) (hXz : f (2 * α + 5) ≠ f (2 * α + 3)) :
    sc α f ≠ f 0 ∧ sc α f ≠ f (2 * α + 3) ∧ sc α f ≠ f (2 * α + 4) ∧
      tc α f ≠ f 0 ∧ tc α f ≠ f (2 * α + 3) ∧ tc α f ≠ f (2 * α + 5) ∧ tc α f ≠ sc α f := by
  unfold tc sc
  generalize f 0 = B at *
  generalize f (2 * α + 3) = z at *
  generalize f (2 * α + 4) = Y at *
  generalize f (2 * α + 5) = X at *
  revert B z Y X; decide

theorem mc_props : mc α f ≠ f 0 ∧ mc α f ≠ f 1 ∧ mc α f ≠ sc α f := PG.firstNot_spec _ _ _

/-- feet positions -/
def Foot (p : ℕ) : Prop :=
  (p % 2 = 0 ∧ p ≤ 2 * α + 2) ∨ (p % 2 = 1 ∧ 2 * α + 7 ≤ p ∧ p ≤ 2 * α + 2 * β + 5)

section
variable {α β f}
variable (hP1 : ∀ p < 2 * α + 2 * β + 7, Foot α β p → f p = f 0)
  (hP2 : f (2 * α + 6) = f (2 * α + 3))
  (hP3 : ∀ p, p + 1 < 2 * α + 2 * β + 7 → f p ≠ f (p + 1))
include hP1 hP2 hP3

theorem nbB {p : ℕ} (hp : p + 1 < 2 * α + 2 * β + 7) (hf : Foot α β p ∨ Foot α β (p + 1)) :
    f p ≠ f 0 ∨ f (p + 1) ≠ f 0 := by
  rcases hf with h | h
  · right; rw [← hP1 p (by omega) h]; exact (hP3 p hp).symm
  · left; rw [← hP1 (p + 1) hp h]; exact hP3 p hp

theorem ne_B_of_left {p : ℕ} (hp : p < 2 * α + 2 * β + 7) (h1 : 1 ≤ p) (hf : Foot α β (p - 1)) :
    f p ≠ f 0 := by
  rw [← hP1 (p - 1) (by omega) hf]
  have := hP3 (p - 1) (by omega); rw [show p - 1 + 1 = p by omega] at this; exact this.symm

theorem segp : sc α f ≠ f 0 ∧ sc α f ≠ f (2 * α + 3) ∧ sc α f ≠ f (2 * α + 4) ∧
      tc α f ≠ f 0 ∧ tc α f ≠ f (2 * α + 3) ∧ tc α f ≠ f (2 * α + 5) ∧ tc α f ≠ sc α f := by
  refine seg_props α f (ne_B_of_left hP1 hP2 hP3 (by omega) (by omega) (by unfold Foot; omega))
    (hP3 (2 * α + 3) (by omega)).symm (hP3 (2 * α + 4) (by omega)).symm ?_
  rw [← hP2]; exact hP3 (2 * α + 5) (by omega)

omit hP1 hP2 hP3 in
theorem inc1_ne : ∀ t, inc1 α f t ≠ sc α f
  | 0 => (mc_props α f).2.2
  | t + 1 => PG.nxt_cs _ _ _ _ (inc1_ne t)

omit hP1 hP2 hP3 in
theorem inc2_ne : ∀ t, inc2 α f t ≠ mc α f
  | 0 => (mc_props α f).2.2.symm
  | t + 1 => PG.nxt_cs _ _ _ _ (inc2_ne t)

theorem pr1_spec {t : ℕ} (ht : t < α) :
    (pr1 α f t).1 ≠ f 0 ∧ (pr1 α f t).1 ≠ f (2 * t + 3) ∧ (pr1 α f t).2 ≠ f 0 ∧
      (pr1 α f t).2 ≠ f (2 * t + 3) ∧ (pr1 α f t).1 ≠ (pr1 α f t).2 ∧ (pr1 α f t).1 ≠ inc1 α f t :=
  PG.nxt_spec _ _ _ _ (ne_B_of_left hP1 hP2 hP3 (by omega) (by omega) (by unfold Foot; omega)).symm
    (segp hP1 hP2 hP3).1 (inc1_ne t)

theorem pr2_spec {t : ℕ} (ht : t < β) :
    (pr2 α f t).1 ≠ f 0 ∧ (pr2 α f t).1 ≠ f (2 * α + 8 + 2 * t) ∧ (pr2 α f t).2 ≠ f 0 ∧
      (pr2 α f t).2 ≠ f (2 * α + 8 + 2 * t) ∧ (pr2 α f t).1 ≠ (pr2 α f t).2 ∧ (pr2 α f t).1 ≠ inc2 α f t :=
  PG.nxt_spec _ _ _ _ (ne_B_of_left hP1 hP2 hP3 (by omega) (by omega) (by unfold Foot; omega)).symm
    (mc_props α f).1 (inc2_ne t)

omit hP1 hP2 hP3 in
theorem inc1_succ (t : ℕ) : inc1 α f (t + 1) = (pr1 α f t).2 := rfl

omit hP1 hP2 hP3 in
theorem inc2_succ (t : ℕ) : inc2 α f (t + 1) = (pr2 α f t).2 := rfl

/-- every wheel color differs from the hub color -/
theorem colU_ne_B {i : ℕ} (hi : i < 2 * α + 2 * β + 5) : colU α f i ≠ f 0 := by
  have sp := segp hP1 hP2 hP3
  rcases idx_cases α i with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [colU_zero]; exact (mc_props α f).1
  · rw [colU_p1a α f ht]; exact (pr1_spec hP1 hP2 hP3 ht).1
  · rw [colU_p1b α f ht]; exact (pr1_spec hP1 hP2 hP3 ht).2.2.1
  · rw [colU_S]; exact sp.1
  · rw [colU_z]; exact ne_B_of_left hP1 hP2 hP3 (by omega) (by omega) (by unfold Foot; omega)
  · rw [colU_t]; exact sp.2.2.2.1
  · rw [colU_s2]; exact sp.1
  · rw [colU_p2a]; exact (pr2_spec hP1 hP2 hP3 (by omega)).1
  · rw [colU_p2b]; exact (pr2_spec hP1 hP2 hP3 (by omega)).2.2.1

/-- consecutive wheel faces differ -/
theorem colU_ww {i : ℕ} (hi : i + 1 < 2 * α + 2 * β + 5) : colU α f i ≠ colU α f (i + 1) := by
  have sp := segp hP1 hP2 hP3
  have mp := mc_props α f
  rcases idx_cases α i with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [colU_zero]
    by_cases hα : α = 0
    · subst hα; rw [show 0 + 1 = 2 * 0 + 1 from rfl, colU_S]; exact mp.2.2
    · rw [show 0 + 1 = 2 * 0 + 1 from rfl, colU_p1a α f (by omega)]
      exact (pr1_spec hP1 hP2 hP3 (t := 0) (by omega)).2.2.2.2.2.symm
  · rw [colU_p1a α f ht, show 2 * t + 1 + 1 = 2 * t + 2 by omega, colU_p1b α f ht]
    exact (pr1_spec hP1 hP2 hP3 ht).2.2.2.2.1
  · rw [colU_p1b α f ht]
    by_cases hl : t + 1 < α
    · rw [show 2 * t + 2 + 1 = 2 * (t + 1) + 1 by omega, colU_p1a α f hl, ← inc1_succ]
      exact (pr1_spec hP1 hP2 hP3 hl).2.2.2.2.2.symm
    · rw [show 2 * t + 2 + 1 = 2 * α + 1 by omega, colU_S, ← inc1_succ]; exact inc1_ne (t + 1)
  · rw [colU_S, colU_z]; exact sp.2.1
  · rw [colU_z, colU_t]; exact sp.2.2.2.2.1.symm
  · rw [colU_t, colU_s2]; exact sp.2.2.2.2.2.2
  · rw [colU_s2, show 2 * α + 4 + 1 = 2 * α + 5 + 2 * 0 by omega, colU_p2a]
    exact (pr2_spec hP1 hP2 hP3 (t := 0) (by omega)).2.2.2.2.2.symm
  · rw [colU_p2a, show 2 * α + 5 + 2 * t + 1 = 2 * α + 6 + 2 * t by omega, colU_p2b]
    exact (pr2_spec hP1 hP2 hP3 (by omega)).2.2.2.2.1
  · rw [colU_p2b, show 2 * α + 6 + 2 * t + 1 = 2 * α + 5 + 2 * (t + 1) by omega, colU_p2a, ← inc2_succ]
    exact (pr2_spec hP1 hP2 hP3 (t := t + 1) (by omega)).2.2.2.2.2.symm

/-- the last wheel face differs from `M` -/
theorem colU_wrap : colU α f (2 * α + 2 * β + 4) ≠ colU α f 0 := by
  rw [colU_zero]
  by_cases hβ : β = 0
  · subst hβ; rw [show 2 * α + 2 * 0 + 4 = 2 * α + 4 by omega, colU_s2]; exact (mc_props α f).2.2.symm
  · rw [show 2 * α + 2 * β + 4 = 2 * α + 6 + 2 * (β - 1) by omega, colU_p2b, ← inc2_succ]
    exact inc2_ne _

theorem fwB {q : ℕ} (hq : q ≤ 2 * α + 2 * β + 7) (he : q = 2 * α + 2 * β + 7 ∨ Foot α β q) :
    MW.fw (2 * α + 2 * β + 7) f q = f 0 := by
  unfold MW.fw; split_ifs with h
  · rfl
  · rcases he with he | he
    · omega
    · exact hP1 q (by omega) he

omit hP1 hP2 hP3 in
theorem fwq {q : ℕ} (hq : q < 2 * α + 2 * β + 7) : MW.fw (2 * α + 2 * β + 7) f q = f q := by
  unfold MW.fw; rw [if_neg (by omega)]

/-- every wheel face differs from its ring neighbors (positions) -/
theorem colU_ring {i q : ℕ} (h1 : 1 ≤ i) (hi : i < 2 * α + 2 * β + 5)
    (hlo : 2 + MW.Sp (t2Mid α β) false (i - 1) ≤ q) (hhi : q ≤ 2 + MW.Sp (t2Mid α β) false i) :
    colU α f i ≠ MW.fw (2 * α + 2 * β + 7) f q := by
  have sp := segp hP1 hP2 hP3
  rw [sp_t2 α β _ (by omega)] at hlo hhi
  rcases idx_cases α i with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl | rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · omega
  · have pp := pr1_spec hP1 hP2 hP3 ht
    rw [colU_p1a α f ht]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * t + 2 ∨ q = 2 * t + 3 by omega) with rfl | rfl
    · rw [fwB hP1 hP2 hP3 (by omega) (Or.inr (by unfold Foot; omega))]; exact pp.1
    · rw [fwq (f := f) (by omega)]; exact pp.2.1
  · have pp := pr1_spec hP1 hP2 hP3 ht
    rw [colU_p1b α f ht]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * t + 3 ∨ q = 2 * t + 4 by omega) with rfl | rfl
    · rw [fwq (f := f) (by omega)]; exact pp.2.2.2.1
    · rw [fwB hP1 hP2 hP3 (by omega) (Or.inr (by unfold Foot; omega))]; exact pp.2.2.1
  · rw [colU_S]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * α + 2 ∨ q = 2 * α + 3 ∨ q = 2 * α + 4 by omega) with rfl | rfl | rfl
    · rw [fwB hP1 hP2 hP3 (by omega) (Or.inr (by unfold Foot; omega))]; exact sp.1
    · rw [fwq (f := f) (by omega)]; exact sp.2.1
    · rw [fwq (f := f) (by omega)]; exact sp.2.2.1
  · rw [colU_z]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * α + 4 ∨ q = 2 * α + 5 by omega) with rfl | rfl
    · rw [fwq (f := f) (by omega)]; exact hP3 (2 * α + 3) (by omega)
    · rw [fwq (f := f) (by omega), ← hP2]; exact (hP3 (2 * α + 5) (by omega)).symm
  · rw [colU_t]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * α + 5 ∨ q = 2 * α + 6 by omega) with rfl | rfl
    · rw [fwq (f := f) (by omega)]; exact sp.2.2.2.2.2.1
    · rw [fwq (f := f) (by omega), hP2]; exact sp.2.2.2.2.1
  · rw [colU_s2]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * α + 6 ∨ q = 2 * α + 7 by omega) with rfl | rfl
    · rw [fwq (f := f) (by omega), hP2]; exact sp.2.1
    · rw [fwB hP1 hP2 hP3 (by omega) (by unfold Foot; omega)]; exact sp.1
  · have pp := pr2_spec hP1 hP2 hP3 (t := t) (by omega)
    rw [colU_p2a]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * α + 7 + 2 * t ∨ q = 2 * α + 8 + 2 * t by omega) with rfl | rfl
    · rw [fwB hP1 hP2 hP3 (by omega) (Or.inr (by unfold Foot; omega))]; exact pp.1
    · rw [fwq (f := f) (by omega)]; exact pp.2.1
  · have pp := pr2_spec hP1 hP2 hP3 (t := t) (by omega)
    rw [colU_p2b]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * α + 8 + 2 * t ∨ q = 2 * α + 9 + 2 * t by omega) with rfl | rfl
    · rw [fwq (f := f) (by omega)]; exact pp.2.2.2.1
    · rw [fwB hP1 hP2 hP3 (by omega) (by unfold Foot; omega)]; exact pp.2.2.1

/-- **The extension is a proper coloring of the odd-hub two-hexagon wheel.** -/
theorem colU_proper (hP4 : f (2 * α + 2 * β + 6) ≠ f 0) :
    Proper (cpE (mwProg (t2Mid α β) false))
      (gx (rq (t2Mid α β) false + 1) ((t2Mid α β).length + 2) f (colU α f) (f 0)) := by
  have mp := mc_props α f
  have hR := rq_t2 α β
  have hL := t2Mid_len α β
  apply proper_of (t2Mid_ne α β)
  · intro p hp; rw [hR] at hp; exact hP3 p (by omega)
  · rw [hR]; exact hP4
  · rw [colU_zero, hP1 2 (by omega) (by unfold Foot; omega)]; exact ⟨mp.1, mp.2.1, mp.1⟩
  · intro i h1 hi q hlo hhi
    rw [hR, show 2 * α + 2 * β + 6 + 1 = 2 * α + 2 * β + 7 by omega]
    rw [hL] at hi
    exact colU_ring hP1 hP2 hP3 h1 (by omega) hlo hhi
  · intro i hi; rw [hL] at hi; exact colU_ww hP1 hP2 hP3 (by omega)
  · rw [hL, show 2 * α + 2 * β + 3 + 1 = 2 * α + 2 * β + 4 by omega]; exact colU_wrap hP1 hP2 hP3
  · intro i hi; rw [hL] at hi; exact (colU_ne_B hP1 hP2 hP3 (by omega)).symm

end

end TH2
end FourColor

import FourColorGeometry.TH.THWord
import FourColorGeometry.PG.PGExt

/-! # The two-hexagon wheel `6 5^a 6 5^b` (`a, b` odd): the extension, no Kempe change

Positions `0 … R-1`, `R = 2α + 2β + 6` (`fw` reads position `R` as `0`).  Given ring colors `f`
with every even position except `2α+4` (the satellite's private face) in the hub color `B = f 0`,
`f (2α+5) = f (2α+3) = y` (the satellite's corners) and adjacent positions different: color the
satellite `S` with `s0 ∉ {B, y, f (2α+4)}`, both its wheel neighbors with the fourth color
`q = B + y + s0`, `M = w_0` with `m ∉ {B, f 1, q}`, and the two pentagon-pair chains between them
by `PG.nxt`, keeping the color handed on different from the color at the far end. -/

namespace FourColor
namespace TH

open _root_.List MW Color StromquistPort Hypermap

variable (α β : ℕ) (f : ℕ → Color)

def s0 : Color :=
  if f (2 * α + 4) = f 0 then PG.firstNot [f 0, f (2 * α + 3), f (2 * α + 3)]
  else f 0 + f (2 * α + 3) + f (2 * α + 4)

def qc : Color := f 0 + f (2 * α + 3) + s0 α f

def mc : Color := PG.firstNot [f 0, f 1, qc α f]

def inc1 : ℕ → Color
  | 0 => mc α f
  | t + 1 => (PG.nxt (f 0) (f (2 * t + 3)) (inc1 t) (qc α f)).2

def inc2 : ℕ → Color
  | 0 => qc α f
  | t + 1 => (PG.nxt (f 0) (f (2 * α + 7 + 2 * t)) (inc2 t) (mc α f)).2

def pr1 (t : ℕ) : Color × Color := PG.nxt (f 0) (f (2 * t + 3)) (inc1 α f t) (qc α f)

def pr2 (t : ℕ) : Color × Color := PG.nxt (f 0) (f (2 * α + 7 + 2 * t)) (inc2 α f t) (mc α f)

/-- **the wheel colors** -/
def colT (i : ℕ) : Color :=
  if i = 0 then mc α f
  else if i ≤ 2 * α then (if i % 2 = 1 then (pr1 α f ((i - 1) / 2)).1 else (pr1 α f ((i - 1) / 2)).2)
  else if i = 2 * α + 1 then qc α f
  else if i = 2 * α + 2 then s0 α f
  else if i = 2 * α + 3 then qc α f
  else if (i - (2 * α + 4)) % 2 = 0 then (pr2 α f ((i - (2 * α + 4)) / 2)).1
  else (pr2 α f ((i - (2 * α + 4)) / 2)).2

/-! ### Evaluation -/

theorem colT_zero : colT α f 0 = mc α f := by simp [colT]

theorem colT_p1a {t : ℕ} (ht : t < α) : colT α f (2 * t + 1) = (pr1 α f t).1 := by
  unfold colT; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]; congr 2; omega

theorem colT_p1b {t : ℕ} (ht : t < α) : colT α f (2 * t + 2) = (pr1 α f t).2 := by
  unfold colT; rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]; congr 2; omega

theorem colT_a : colT α f (2 * α + 1) = qc α f := by
  unfold colT; rw [if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem colT_s : colT α f (2 * α + 2) = s0 α f := by
  unfold colT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem colT_a2 : colT α f (2 * α + 3) = qc α f := by
  unfold colT; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]

theorem colT_p2a (t : ℕ) : colT α f (2 * α + 4 + 2 * t) = (pr2 α f t).1 := by
  unfold colT
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_pos (by omega)]
  congr 2; omega

theorem colT_p2b (t : ℕ) : colT α f (2 * α + 5 + 2 * t) = (pr2 α f t).2 := by
  unfold colT
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]
  congr 2; omega

theorem idx_cases (i : ℕ) :
    i = 0 ∨ (∃ t < α, i = 2 * t + 1) ∨ (∃ t < α, i = 2 * t + 2) ∨ i = 2 * α + 1 ∨ i = 2 * α + 2 ∨
      i = 2 * α + 3 ∨ (∃ t, i = 2 * α + 4 + 2 * t) ∨ (∃ t, i = 2 * α + 5 + 2 * t) := by
  by_cases h0 : i = 0; · exact Or.inl h0
  by_cases h1 : i ≤ 2 * α
  · rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact Or.inr (Or.inr (Or.inl ⟨k - 1, by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨k, by omega, by omega⟩)
  by_cases h2 : i ≤ 2 * α + 3; · omega
  rcases Nat.even_or_odd (i - (2 * α + 4)) with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k, by omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, by omega⟩))))))

/-! ### Color facts -/

theorem s0_props (h1 : f 0 ≠ f (2 * α + 3)) (h2 : f (2 * α + 4) ≠ f (2 * α + 3)) :
    s0 α f ≠ f 0 ∧ s0 α f ≠ f (2 * α + 3) ∧ s0 α f ≠ f (2 * α + 4) ∧
      qc α f ≠ f 0 ∧ qc α f ≠ f (2 * α + 3) ∧ qc α f ≠ s0 α f := by
  unfold qc s0
  generalize f 0 = B at *
  generalize f (2 * α + 3) = y at *
  generalize f (2 * α + 4) = p at *
  revert B y p; decide

theorem mc_props : mc α f ≠ f 0 ∧ mc α f ≠ f 1 ∧ mc α f ≠ qc α f := PG.firstNot_spec _ _ _

section
variable {α β f}
variable (hP1 : ∀ p < 2 * α + 2 * β + 6, p % 2 = 0 → p ≠ 2 * α + 4 → f p = f 0)
  (hP2 : f (2 * α + 5) = f (2 * α + 3))
  (hP3 : ∀ p, p + 1 < 2 * α + 2 * β + 6 → f p ≠ f (p + 1))
include hP1 hP2 hP3

theorem hodd {p : ℕ} (hp : p < 2 * α + 2 * β + 6) (ho : p % 2 = 1) : f p ≠ f 0 := by
  by_cases h5 : p = 2 * α + 5
  · subst h5; rw [hP2, ← hP1 (2 * α + 2) (by omega) (by omega) (by omega)]
    exact (hP3 (2 * α + 2) (by omega)).symm
  · rw [← hP1 (p - 1) (by omega) (by omega) (by omega)]
    have := hP3 (p - 1) (by omega); rw [show p - 1 + 1 = p by omega] at this; exact this.symm

theorem hy : f 0 ≠ f (2 * α + 3) := (hodd hP1 hP2 hP3 (by omega) (by omega)).symm

theorem hpy : f (2 * α + 4) ≠ f (2 * α + 3) := (hP3 (2 * α + 3) (by omega)).symm

theorem s0p : s0 α f ≠ f 0 ∧ s0 α f ≠ f (2 * α + 3) ∧ s0 α f ≠ f (2 * α + 4) ∧
      qc α f ≠ f 0 ∧ qc α f ≠ f (2 * α + 3) ∧ qc α f ≠ s0 α f :=
  s0_props α f (hy hP1 hP2 hP3) (hpy hP1 hP2 hP3)

omit hP1 hP2 hP3 in
theorem inc1_ne : ∀ t, inc1 α f t ≠ qc α f
  | 0 => (mc_props α f).2.2
  | t + 1 => PG.nxt_cs _ _ _ _ (inc1_ne t)

theorem inc2_ne : ∀ t, inc2 α f t ≠ mc α f
  | 0 => (mc_props α f).2.2.symm
  | t + 1 => PG.nxt_cs _ _ _ _ (inc2_ne t)

theorem pr1_spec {t : ℕ} (ht : t < α) :
    (pr1 α f t).1 ≠ f 0 ∧ (pr1 α f t).1 ≠ f (2 * t + 3) ∧ (pr1 α f t).2 ≠ f 0 ∧
      (pr1 α f t).2 ≠ f (2 * t + 3) ∧ (pr1 α f t).1 ≠ (pr1 α f t).2 ∧ (pr1 α f t).1 ≠ inc1 α f t :=
  PG.nxt_spec _ _ _ _ (hodd hP1 hP2 hP3 (by omega) (by omega)).symm (s0p hP1 hP2 hP3).2.2.2.1 (inc1_ne t)

theorem pr2_spec {t : ℕ} (ht : t < β) :
    (pr2 α f t).1 ≠ f 0 ∧ (pr2 α f t).1 ≠ f (2 * α + 7 + 2 * t) ∧ (pr2 α f t).2 ≠ f 0 ∧
      (pr2 α f t).2 ≠ f (2 * α + 7 + 2 * t) ∧ (pr2 α f t).1 ≠ (pr2 α f t).2 ∧ (pr2 α f t).1 ≠ inc2 α f t :=
  PG.nxt_spec _ _ _ _ (hodd hP1 hP2 hP3 (by omega) (by omega)).symm (mc_props α f).1
    (inc2_ne hP1 hP2 hP3 t)

omit hP1 hP2 hP3 in
theorem inc1_succ (t : ℕ) : inc1 α f (t + 1) = (pr1 α f t).2 := rfl

omit hP1 hP2 hP3 in
theorem inc2_succ (t : ℕ) : inc2 α f (t + 1) = (pr2 α f t).2 := rfl

/-- every wheel color differs from the hub color -/
theorem colT_ne_B {i : ℕ} (hi : i < 2 * α + 2 * β + 4) : colT α f i ≠ f 0 := by
  have sp := s0p hP1 hP2 hP3
  rcases idx_cases α i with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [colT_zero]; exact (mc_props α f).1
  · rw [colT_p1a α f ht]; exact (pr1_spec hP1 hP2 hP3 ht).1
  · rw [colT_p1b α f ht]; exact (pr1_spec hP1 hP2 hP3 ht).2.2.1
  · rw [colT_a]; exact sp.2.2.2.1
  · rw [colT_s]; exact sp.1
  · rw [colT_a2]; exact sp.2.2.2.1
  · rw [colT_p2a]; exact (pr2_spec hP1 hP2 hP3 (by omega)).1
  · rw [colT_p2b]; exact (pr2_spec hP1 hP2 hP3 (by omega)).2.2.1

/-- consecutive wheel faces differ -/
theorem colT_ww {i : ℕ} (hi : i + 1 < 2 * α + 2 * β + 4) : colT α f i ≠ colT α f (i + 1) := by
  have sp := s0p hP1 hP2 hP3
  have mp := mc_props α f
  rcases idx_cases α i with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [colT_zero]
    by_cases hα : α = 0
    · subst hα; rw [show 0 + 1 = 2 * 0 + 1 from rfl, colT_a]; exact mp.2.2
    · rw [show 0 + 1 = 2 * 0 + 1 from rfl, colT_p1a α f (by omega)]
      exact (pr1_spec hP1 hP2 hP3 (t := 0) (by omega)).2.2.2.2.2.symm
  · rw [colT_p1a α f ht, show 2 * t + 1 + 1 = 2 * t + 2 by omega, colT_p1b α f ht]
    exact (pr1_spec hP1 hP2 hP3 ht).2.2.2.2.1
  · rw [colT_p1b α f ht]
    by_cases hl : t + 1 < α
    · rw [show 2 * t + 2 + 1 = 2 * (t + 1) + 1 by omega, colT_p1a α f hl, ← inc1_succ]
      exact (pr1_spec hP1 hP2 hP3 hl).2.2.2.2.2.symm
    · rw [show 2 * t + 2 + 1 = 2 * α + 1 by omega, colT_a, ← inc1_succ]; exact inc1_ne (t + 1)
  · rw [colT_a, colT_s]; exact sp.2.2.2.2.2
  · rw [colT_s, colT_a2]; exact sp.2.2.2.2.2.symm
  · rw [colT_a2, show 2 * α + 3 + 1 = 2 * α + 4 + 2 * 0 by omega, colT_p2a]
    exact (pr2_spec hP1 hP2 hP3 (t := 0) (by omega)).2.2.2.2.2.symm
  · rw [colT_p2a, show 2 * α + 4 + 2 * t + 1 = 2 * α + 5 + 2 * t by omega, colT_p2b]
    exact (pr2_spec hP1 hP2 hP3 (by omega)).2.2.2.2.1
  · rw [colT_p2b, show 2 * α + 5 + 2 * t + 1 = 2 * α + 4 + 2 * (t + 1) by omega, colT_p2a, ← inc2_succ]
    exact (pr2_spec hP1 hP2 hP3 (t := t + 1) (by omega)).2.2.2.2.2.symm

/-- the last wheel face differs from `M` -/
theorem colT_wrap : colT α f (2 * α + 2 * β + 3) ≠ colT α f 0 := by
  rw [colT_zero]
  by_cases hβ : β = 0
  · subst hβ; rw [show 2 * α + 2 * 0 + 3 = 2 * α + 3 by omega, colT_a2]; exact (mc_props α f).2.2.symm
  · rw [show 2 * α + 2 * β + 3 = 2 * α + 5 + 2 * (β - 1) by omega, colT_p2b, ← inc2_succ]
    exact inc2_ne hP1 hP2 hP3 _

theorem fwB {q : ℕ} (hq : q ≤ 2 * α + 2 * β + 6) (he : q % 2 = 0) (h4 : q ≠ 2 * α + 4) :
    MW.fw (2 * α + 2 * β + 6) f q = f 0 := by
  unfold MW.fw; split_ifs with h
  · rfl
  · exact hP1 q (by omega) he h4

omit hP1 hP2 hP3 in
theorem fwq {q : ℕ} (hq : q < 2 * α + 2 * β + 6) : MW.fw (2 * α + 2 * β + 6) f q = f q := by
  unfold MW.fw; rw [if_neg (by omega)]

/-- every wheel face differs from its ring neighbors (positions) -/
theorem colT_ring {i q : ℕ} (h1 : 1 ≤ i) (hi : i < 2 * α + 2 * β + 4)
    (hlo : 2 + MW.Sp (thMid α β) false (i - 1) ≤ q) (hhi : q ≤ 2 + MW.Sp (thMid α β) false i) :
    colT α f i ≠ MW.fw (2 * α + 2 * β + 6) f q := by
  have sp := s0p hP1 hP2 hP3
  rw [sp_th α β _ (by omega)] at hlo hhi
  rcases idx_cases α i with rfl | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | rfl | rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · omega
  · have pp := pr1_spec hP1 hP2 hP3 ht
    rw [colT_p1a α f ht]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * t + 2 ∨ q = 2 * t + 3 by omega) with rfl | rfl
    · rw [fwB hP1 hP2 hP3 (by omega) (by omega) (by omega)]; exact pp.1
    · rw [fwq (f := f) (by omega)]; exact pp.2.1
  · have pp := pr1_spec hP1 hP2 hP3 ht
    rw [colT_p1b α f ht]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * t + 3 ∨ q = 2 * t + 4 by omega) with rfl | rfl
    · rw [fwq (f := f) (by omega)]; exact pp.2.2.2.1
    · rw [fwB hP1 hP2 hP3 (by omega) (by omega) (by omega)]; exact pp.2.2.1
  · rw [colT_a]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * α + 2 ∨ q = 2 * α + 3 by omega) with rfl | rfl
    · rw [fwB hP1 hP2 hP3 (by omega) (by omega) (by omega)]; exact sp.2.2.2.1
    · rw [fwq (f := f) (by omega)]; exact sp.2.2.2.2.1
  · rw [colT_s]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * α + 3 ∨ q = 2 * α + 4 ∨ q = 2 * α + 5 by omega) with rfl | rfl | rfl
    · rw [fwq (f := f) (by omega)]; exact sp.2.1
    · rw [fwq (f := f) (by omega)]; exact sp.2.2.1
    · rw [fwq (f := f) (by omega), hP2]; exact sp.2.1
  · rw [colT_a2]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * α + 5 ∨ q = 2 * α + 6 by omega) with rfl | rfl
    · rw [fwq (f := f) (by omega), hP2]; exact sp.2.2.2.2.1
    · rw [fwB hP1 hP2 hP3 (by omega) (by omega) (by omega)]; exact sp.2.2.2.1
  · have pp := pr2_spec hP1 hP2 hP3 (t := t) (by omega)
    rw [colT_p2a]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * α + 6 + 2 * t ∨ q = 2 * α + 7 + 2 * t by omega) with rfl | rfl
    · rw [fwB hP1 hP2 hP3 (by omega) (by omega) (by omega)]; exact pp.1
    · rw [fwq (f := f) (by omega)]; exact pp.2.1
  · have pp := pr2_spec hP1 hP2 hP3 (t := t) (by omega)
    rw [colT_p2b]
    split_ifs at hlo hhi <;> (try omega)
    rcases (show q = 2 * α + 7 + 2 * t ∨ q = 2 * α + 8 + 2 * t by omega) with rfl | rfl
    · rw [fwq (f := f) (by omega)]; exact pp.2.2.2.1
    · rw [fwB hP1 hP2 hP3 (by omega) (by omega) (by omega)]; exact pp.2.2.1

/-- **The extension is a proper coloring of the two-hexagon wheel.** -/
theorem colT_proper :
    Proper (cpE (mwProg (thMid α β) false))
      (gx (rq (thMid α β) false + 1) ((thMid α β).length + 2) f (colT α f) (f 0)) := by
  have mp := mc_props α f
  have hR := rq_th α β
  have hL := thMid_len α β
  apply proper_of (thMid_ne α β)
  · intro p hp; rw [hR] at hp; exact hP3 p (by omega)
  · rw [hR]; exact hodd hP1 hP2 hP3 (by omega) (by omega)
  · rw [colT_zero, hP1 2 (by omega) (by omega) (by omega)]; exact ⟨mp.1, mp.2.1, mp.1⟩
  · intro i h1 hi q hlo hhi
    rw [hR, show 2 * α + 2 * β + 5 + 1 = 2 * α + 2 * β + 6 by omega]
    rw [hL] at hi
    exact colT_ring hP1 hP2 hP3 h1 (by omega) hlo hhi
  · intro i hi; rw [hL] at hi; exact colT_ww hP1 hP2 hP3 (by omega)
  · rw [hL, show 2 * α + 2 * β + 2 + 1 = 2 * α + 2 * β + 3 by omega]; exact colT_wrap hP1 hP2 hP3
  · intro i hi; rw [hL] at hi; exact (colT_ne_B hP1 hP2 hP3 (by omega)).symm

end

end TH
end FourColor

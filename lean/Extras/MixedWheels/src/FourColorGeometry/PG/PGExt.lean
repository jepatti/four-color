import FourColorGeometry.PG.PGLegal

/-! # Pentagon wheel with one gap, even hub degree: the extension (no Kempe change)

`j` odd, ring `R = j + 4`.  Given ring colors `fn` with every foot (name `1` and the even names
`≥ 4`) one color `B` and adjacent ring names different, color the hub `B`, the last wheel face
`w_{j+1}` with a color `cs ∉ {B, fn 2, fn 3}`, and the pairs `(w_{2t}, w_{2t+1})` left to right
from their two-color lists, keeping the color handed on different from `cs`. -/

namespace FourColor
namespace PG

open _root_.List Color StromquistPort

/-- the first color not in `l` -/
def firstNot (l : List Color) : Color := ([c0, c1, c2, c3].find? (fun x => !l.contains x)).getD c0

theorem firstNot_spec (a b c : Color) : firstNot [a, b, c] ≠ a ∧ firstNot [a, b, c] ≠ b ∧ firstNot [a, b, c] ≠ c := by
  revert a b c; decide

/-- colors of one pentagon pair: list `≠ B, a`, first `≠ inc`, second `≠ cs` -/
def nxt (B a inc cs : Color) : Color × Color :=
  if inc ≠ B ∧ inc ≠ a then (B + a + inc, inc)
  else (B + a + firstNot [B, a, cs], firstNot [B, a, cs])

theorem nxt_cs (B a inc cs : Color) (h : inc ≠ cs) : (nxt B a inc cs).2 ≠ cs := by
  revert B a inc cs; decide

theorem nxt_spec (B a inc cs : Color) (hBa : B ≠ a) (hcs : cs ≠ B) (hinc : inc ≠ cs) :
    let p := nxt B a inc cs
    p.1 ≠ B ∧ p.1 ≠ a ∧ p.2 ≠ B ∧ p.2 ≠ a ∧ p.1 ≠ p.2 ∧ p.1 ≠ inc := by
  revert B a inc cs; decide

variable (j : ℕ) (fn : ℕ → Color) (B : Color)

/-- color of the odd corner `r_{2t+1}` of pair `t` -/
def aC (t : ℕ) : Color := if t = 0 then fn 0 else fn (j + 4 - 2 * t)

def cS : Color := firstNot [B, fn 2, fn 3]

/-- color handed into pair `t` -/
def incP : ℕ → Color
  | 0 => fn 2
  | t + 1 => (nxt B (aC j fn t) (incP t) (cS fn B)).2

def wc (i : ℕ) : Color :=
  if i = j + 1 then cS fn B
  else if i % 2 = 0 then (nxt B (aC j fn (i / 2)) (incP j fn B (i / 2)) (cS fn B)).1
  else (nxt B (aC j fn (i / 2)) (incP j fn B (i / 2)) (cS fn B)).2

/-- **the extension** -/
def colE (x : ℕ) : Color :=
  if x < j + 4 then fn x else if x = j + 4 + (j + 2) then B else wc j fn B (x - (j + 4))

theorem wa_cases {j i x : ℕ} (h : WA j i x) : x < j + 4 ∧ ((i = 0 ∧ x ≤ 2) ∨
    (1 ≤ i ∧ ((x = 0 ∧ i = 1) ∨ (x ≠ 0 ∧ (x = j + 5 - i ∨ x = j + 4 - i)))) ∨ (i = j + 1 ∧ x = 2)) := by
  unfold WA MW.xe at h
  by_cases h0 : x = 0
  · rw [if_pos h0] at h; omega
  · rw [if_neg h0] at h; omega

def Foot (x : ℕ) : Prop := x = 1 ∨ (4 ≤ x ∧ x % 2 = 0)

variable {j fn B}

section
variable (hj : j % 2 = 1) (hf : ∀ x < j + 4, Foot x → fn x = B)
  (hr : ∀ x y, x < j + 4 → y < j + 4 → (x = y + 1 ∨ (x = 0 ∧ y = j + 3)) → fn x ≠ fn y)
include hj hf hr

theorem nonfoot {x : ℕ} (hx : x < j + 4) (hn : ¬ Foot x) : fn x ≠ B := by
  unfold Foot at hn
  by_cases h0 : x = 0
  · subst h0; rw [← hf 1 (by omega) (Or.inl rfl)]; exact (hr 1 0 (by omega) (by omega) (Or.inl rfl)).symm
  by_cases h2 : x = 2
  · subst h2; rw [← hf 1 (by omega) (Or.inl rfl)]; exact hr 2 1 (by omega) (by omega) (Or.inl rfl)
  by_cases h3 : x = 3
  · subst h3; rw [← hf 4 (by omega) (by right; omega)]; exact (hr 4 3 (by omega) (by omega) (Or.inl rfl)).symm
  · rw [← hf (x - 1) (by omega) (by right; omega)]; exact hr x (x - 1) hx (by omega) (Or.inl (by omega))

omit hj hf hr in
theorem cs_spec : cS fn B ≠ B ∧ cS fn B ≠ fn 2 ∧ cS fn B ≠ fn 3 := firstNot_spec _ _ _

theorem aC_ne {t : ℕ} (ht : 2 * t + 1 ≤ j) : B ≠ aC j fn t := by
  unfold aC; split_ifs with h
  · exact (nonfoot hj hf hr (by omega) (by unfold Foot; omega)).symm
  · exact (nonfoot hj hf hr (by omega) (by unfold Foot; omega)).symm

omit hj hf hr in
theorem incP_ne (hc : fn 2 ≠ cS fn B) : ∀ t, incP j fn B t ≠ cS fn B
  | 0 => hc
  | t + 1 => nxt_cs _ _ _ _ (incP_ne hc t)

theorem pair_spec {t : ℕ} (ht : 2 * t + 1 ≤ j) :
    let p := nxt B (aC j fn t) (incP j fn B t) (cS fn B)
    p.1 ≠ B ∧ p.1 ≠ aC j fn t ∧ p.2 ≠ B ∧ p.2 ≠ aC j fn t ∧ p.1 ≠ p.2 ∧ p.1 ≠ incP j fn B t :=
  nxt_spec _ _ _ _ (aC_ne hj hf hr ht) (cs_spec (fn := fn) (B := B)).1
    (incP_ne (cs_spec (fn := fn) (B := B)).2.1.symm t)

omit hf hr in
theorem wc_even {t : ℕ} (ht : 2 * t + 1 ≤ j) :
    wc j fn B (2 * t) = (nxt B (aC j fn t) (incP j fn B t) (cS fn B)).1 := by
  unfold wc; rw [if_neg (by omega), if_pos (by omega), show 2 * t / 2 = t by omega]

omit hf hr in
theorem wc_odd {t : ℕ} (ht : 2 * t + 1 ≤ j) :
    wc j fn B (2 * t + 1) = (nxt B (aC j fn t) (incP j fn B t) (cS fn B)).2 := by
  unfold wc; rw [if_neg (by omega), if_neg (by omega), show (2 * t + 1) / 2 = t by omega]

omit hj hf hr in
theorem wc_last : wc j fn B (j + 1) = cS fn B := by unfold wc; rw [if_pos rfl]

theorem wc_ne_B {i : ℕ} (hi : i < j + 2) : wc j fn B i ≠ B := by
  by_cases hl : i = j + 1
  · subst hl; rw [wc_last]; exact (cs_spec (fn := fn) (B := B)).1
  obtain ⟨t, rfl | rfl⟩ : ∃ t, i = 2 * t ∨ i = 2 * t + 1 := ⟨i / 2, by omega⟩
  · rw [wc_even hj (by omega)]; exact (pair_spec hj hf hr (by omega)).1
  · rw [wc_odd hj (by omega)]; exact (pair_spec hj hf hr (by omega)).2.2.1

theorem ww_ne {i : ℕ} (hi : i + 1 < j + 2) : wc j fn B (i + 1) ≠ wc j fn B i := by
  by_cases hl : i + 1 = j + 1
  · obtain ⟨t, rfl⟩ : ∃ t, i = 2 * t + 1 := ⟨i / 2, by omega⟩
    rw [hl, wc_last, wc_odd hj (by omega)]
    exact (incP_ne (cs_spec (fn := fn) (B := B)).2.1.symm (t + 1)).symm
  obtain ⟨t, rfl | rfl⟩ : ∃ t, i = 2 * t ∨ i = 2 * t + 1 := ⟨i / 2, by omega⟩
  · rw [wc_odd hj (by omega), wc_even hj (by omega)]
    exact (pair_spec hj hf hr (by omega)).2.2.2.2.1.symm
  · rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega, wc_even hj (by omega), wc_odd hj (by omega)]
    exact (pair_spec hj hf hr (t := t + 1) (by omega)).2.2.2.2.2

theorem wr_ne {i x : ℕ} (hi : i < j + 2) (hw : WA j i x) : fn x ≠ wc j fn B i := by
  have hx : x < j + 4 := hw.1
  have hfoot : ∀ y, y < j + 4 → Foot y → wc j fn B i ≠ B → fn y ≠ wc j fn B i := by
    intro y hy hfy hne; rw [hf y hy hfy]; exact hne.symm
  have hB := wc_ne_B hj hf hr hi
  by_cases hl : i = j + 1
  · subst hl
    rw [wc_last]
    have hx' : x = 2 ∨ x = 3 ∨ x = 4 := by have := wa_cases hw; omega
    rcases hx' with rfl | rfl | rfl
    · exact (cs_spec (fn := fn) (B := B)).2.1.symm
    · exact (cs_spec (fn := fn) (B := B)).2.2.symm
    · rw [hf 4 (by omega) (by unfold Foot; omega)]; exact (cs_spec (fn := fn) (B := B)).1.symm
  obtain ⟨t, rfl | rfl⟩ : ∃ t, i = 2 * t ∨ i = 2 * t + 1 := ⟨i / 2, by omega⟩
  · have sp := pair_spec hj hf hr (t := t) (by omega)
    rw [wc_even hj (by omega)]
    rw [wc_even hj (by omega)] at hB
    by_cases ht0 : t = 0
    · subst ht0
      have hx' : x = 0 ∨ x = 1 ∨ x = 2 := by have := wa_cases hw; omega
      rcases hx' with rfl | rfl | rfl
      · have : aC j fn 0 = fn 0 := by simp [aC]
        rw [← this]; exact sp.2.1.symm
      · rw [hf 1 (by omega) (Or.inl rfl)]; exact sp.1.symm
      · have : incP j fn B 0 = fn 2 := rfl
        rw [← this]; exact sp.2.2.2.2.2.symm
    · have hx' : x = j + 5 - 2 * t ∨ x = j + 4 - 2 * t := by
        have := wa_cases hw; omega
      rcases hx' with h | h
      · rw [hf x hx (by unfold Foot; omega)]; exact sp.1.symm
      · have : aC j fn t = fn x := by simp [aC, ht0, h]
        rw [← this]; exact sp.2.1.symm
  · have sp := pair_spec hj hf hr (t := t) (by omega)
    rw [wc_odd hj (by omega)]
    rw [wc_odd hj (by omega)] at hB
    have hx' : (t = 0 ∧ x = 0) ∨ (1 ≤ t ∧ x = j + 4 - 2 * t) ∨ x = j + 3 - 2 * t := by
      have := wa_cases hw; omega
    rcases hx' with ⟨rfl, rfl⟩ | ⟨ht, h⟩ | h
    · have : aC j fn 0 = fn 0 := by simp [aC]
      rw [← this]; exact sp.2.2.2.1.symm
    · have : aC j fn t = fn x := by simp [aC, show t ≠ 0 by omega, h]
      rw [← this]; exact sp.2.2.2.1.symm
    · rw [hf x hx (by unfold Foot; omega)]; exact sp.2.2.1.symm

omit hj hf hr in
theorem colE_ring {x : ℕ} (hx : x < j + 4) : colE j fn B x = fn x := by unfold colE; rw [if_pos hx]

omit hj hf hr in
theorem colE_hub : colE j fn B (j + 4 + (j + 2)) = B := by unfold colE; rw [if_neg (by omega), if_pos rfl]

omit hj hf hr in
theorem colE_wheel {i : ℕ} (hi : i < j + 2) : colE j fn B (j + 4 + i) = wc j fn B i := by
  unfold colE; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem se_ne {x y : ℕ} (h : SE j x y) : colE j fn B x ≠ colE j fn B y := by
  rcases h with ⟨hx, hy, he⟩ | ⟨i, hi, rfl, hw⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨rfl, ⟨i, hi, rfl⟩ | rfl⟩
  · rw [colE_ring hx, colE_ring hy]; exact hr x y hx hy he
  · rw [colE_ring hw.1, colE_wheel hi]; exact wr_ne hj hf hr hi hw
  · rw [show j + 4 + i + 1 = j + 4 + (i + 1) by omega, colE_wheel hi, colE_wheel (by omega)]
    exact ww_ne hj hf hr hi
  · rw [colE_wheel hi, colE_hub]; exact wc_ne_B hj hf hr hi
  · rw [colE_ring (by omega), colE_hub]; exact nonfoot hj hf hr (by omega) (by unfold Foot; omega)

/-- **The extension is a proper coloring of the gap configuration.** -/
theorem colE_proper : Proper (cpE (pgProg j)) (colE j fn B) := by
  intro e he
  rw [cpE_pg] at he
  rcases pgE_sound j e he with h | h
  · exact se_ne hj hf hr h
  · exact (se_ne hj hf hr h).symm

/-- **Every such ring coloring is the trace of a coloring of the configuration.** -/
theorem ntf_pg : MW.NTf (pgProg j) (trace ((range (j + 4)).map fn)) := by
  refine ⟨colE j fn B, colE_proper hj hf hr, ?_⟩
  rw [cprsize_pg]
  congr 1
  exact map_congr_left (fun x hx => (colE_ring (by simpa using hx)).symm)

end

end PG
end FourColor

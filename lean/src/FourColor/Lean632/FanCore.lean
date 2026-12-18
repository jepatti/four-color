import FourColor.Lean632.FanRegions
import FourColor.Lean632.FanExt

/-!
# The combinatorial core of the odd n − 2 fan lemma (obligation O3)

For the n − 2 fan with n = 2T + 3 odd and the sparse contract cc*, every contract-compatible
ring trace lies in the Kempe co-closure of the extendable traces (`fan_core`).  This is the hand
hand proof of the odd case (Steps 2-4), with the Kempe chains read off the chromograms
(`FanRegions`) and the five-colorings checked by the automaton of `FanExt`.
-/

namespace FourColor
namespace Fan

open Color

/-- The ring trace of a ring coloring (positions `0 .. 2T + 3`, `φ (2T + 4) = φ 0`). -/
def fanTrace (T : ℕ) (φ : ℕ → Color) : List Color :=
  (List.range (2 * T + 4)).map fun i => φ i + φ (i + 1)

/-- cc*-compatible ring colorings ("M*-compatible", hub color `φ 4`). -/
structure Compat (T : ℕ) (φ : ℕ → Color) : Prop where
  wrap : φ (2 * T + 4) = φ 0
  proper : ∀ i < 2 * T + 4, φ i ≠ φ (i + 1)
  r1 : φ 2 = φ 0
  odd : ∀ t < T, φ (2 * t + 4) = φ 4
  h2 : φ 0 ≠ φ 4
  h1 : φ (2 * T + 3) ≠ φ 4

/-- The traces of extendable ring colorings. -/
def ExtT (T : ℕ) (et : List Color) : Prop :=
  ∃ φ, φ (2 * T + 4) = φ 0 ∧ fanTrace T φ = et ∧ Ext T φ

/-- The traces of compatible ring colorings. -/
def SC (T : ℕ) (et : List Color) : Prop := ∃ φ, Compat T φ ∧ fanTrace T φ = et

/-! ### Regions -/

/-- Same region (symmetric form of `SR`). -/
def Rg (w : Chromogram) (p q : ℕ) : Prop :=
  ht w p = ht w q ∧ ∀ t, min p q ≤ t → t ≤ max p q → ht w p ≤ ht w t

theorem Rg.refl (w : Chromogram) (p : ℕ) : Rg w p p :=
  ⟨rfl, fun t h1 h2 => by rw [show t = p by omega]⟩

theorem Rg.symm {w : Chromogram} {p q : ℕ} (h : Rg w p q) : Rg w q p :=
  ⟨h.1.symm, fun t h1 h2 => by rw [← h.1]; exact h.2 t (by omega) (by omega)⟩

theorem Rg.trans {w : Chromogram} {p q r : ℕ} (h1 : Rg w p q) (h2 : Rg w q r) : Rg w p r := by
  refine ⟨h1.1.trans h2.1, fun t ht1 ht2 => ?_⟩
  rcases (show (min p q ≤ t ∧ t ≤ max p q) ∨ (min q r ≤ t ∧ t ≤ max q r) by omega) with h | h
  · exact h1.2 t h.1 h.2
  · rw [h1.1]; exact h2.2 t h.1 h.2

theorem Rg.of_SR {w : Chromogram} {p q : ℕ} (hpq : p ≤ q) (h : SR w p q) : Rg w p q :=
  ⟨h.1, fun t h1 h2 => h.2 t (by omega) (by omega)⟩

theorem Rg.SR {w : Chromogram} {p q : ℕ} (hpq : p ≤ q) (h : Rg w p q) : SR w p q :=
  ⟨h.1, fun t h1 h2 => h.2 t (by omega) (by omega)⟩

/-- **Lemma N** (non-crossing). -/
theorem Rg.noncross {w : Chromogram} {p q r s : ℕ} (hpq : p < q) (hqr : q < r) (hrs : r < s)
    (h1 : Rg w p r) (h2 : Rg w q s) : Rg w p q := by
  obtain ⟨e1, l1⟩ := h1
  obtain ⟨e2, l2⟩ := h2
  have a := l1 q (by omega) (by omega)
  have b := l2 r (by omega) (by omega)
  refine ⟨by omega, fun t ht1 ht2 => l1 t (by omega) (by omega)⟩

/-! ### Traces, flips -/

theorem fanTrace_length (T : ℕ) (φ : ℕ → Color) : (fanTrace T φ).length = 2 * T + 4 := by
  simp [fanTrace]

theorem fanTrace_getD (T : ℕ) (φ : ℕ → Color) {i : ℕ} (hi : i < 2 * T + 4) :
    (fanTrace T φ).getD i 0 = φ i + φ (i + 1) := by
  simp [fanTrace, List.getD_eq_getElem?_getD, hi]

/-- Flip the colors by `c1` where `δ` holds. -/
def flip (φ : ℕ → Color) (δ : ℕ → Bool) (i : ℕ) : Color := if δ i then φ i + c1 else φ i

theorem tog_range' (t : ℕ → Bool) (f : ℕ → Color) :
    ∀ n s, tog t s ((List.range' s n).map f) = (List.range' s n).map fun i => tg (t i) (f i)
  | 0, _ => rfl
  | n + 1, s => by simp [List.range'_succ, tog, tog_range' t f n (s + 1)]

theorem fanTrace_flip (T : ℕ) (φ : ℕ → Color) (δ : ℕ → Bool) :
    fanTrace T (flip φ δ) = tog (fun j => δ j != δ (j + 1)) 0 (fanTrace T φ) := by
  simp only [fanTrace, List.range_eq_range', tog_range']
  apply List.map_congr_left
  intro i _
  simp only [flip, tg]
  generalize φ i = x; generalize φ (i + 1) = y
  cases δ i <;> cases δ (i + 1) <;> simp <;> revert x y <;> decide

/-! ### The regions of a chromogram matching a fan trace -/

section Match

variable {T : ℕ} {ψ : ℕ → Color} {w : Chromogram}

theorem m_len (hm : matchg [] (fanTrace T ψ) w = true) : w.length = 2 * T + 4 := by
  rw [matchg_length _ _ _ hm, fanTrace_length]

theorem ht_succ' {i : ℕ} (hi : i < w.length) : ht w (i + 1) = ht w i + sym (w.getD i .skip) := by
  obtain ⟨s, rest, h⟩ : ∃ s rest, w.drop i = s :: rest :=
    List.exists_cons_of_ne_nil (by simp; omega)
  rw [ht_succ h]
  have : w.getD i .skip = s := by
    rw [List.getD_eq_getElem?_getD, ← List.head?_drop, h]; rfl
  rw [this]

theorem m_edge (hm : matchg [] (fanTrace T ψ) w = true) {i : ℕ} (hi : i < 2 * T + 4) :
    ψ i + ψ (i + 1) ≠ 0 ∧ (w.getD i .skip = .skip ↔ ψ i + ψ (i + 1) = c1) := by
  have := matchg_get [] _ w hm i (by rw [fanTrace_length]; exact hi)
  rwa [fanTrace_getD T ψ hi] at this

theorem hi_add_of_ne : ∀ x y : Color, x + y ≠ 0 →
    ((x + y = c1) ↔ (x.hi = y.hi)) := by decide

theorem m_ht_eq (hm : matchg [] (fanTrace T ψ) w = true) {i : ℕ} (hi : i < 2 * T + 4)
    (h : (ψ i).hi = (ψ (i + 1)).hi) : ht w (i + 1) = ht w i := by
  obtain ⟨h0, hs⟩ := m_edge hm hi
  rw [ht_succ' (by rw [m_len hm]; exact hi), hs.2 ((hi_add_of_ne _ _ h0).2 h)]
  simp [sym]

/-- Color classes follow the parity of the height. -/
theorem m_hi (hm : matchg [] (fanTrace T ψ) w = true) :
    ∀ i ≤ 2 * T + 4, (ψ i).hi = ((ψ 0).hi ^^ decide (ht w i % 2 = 1))
  | 0, _ => by simp [ht]
  | i + 1, hi => by
    have ih := m_hi hm i (by omega)
    obtain ⟨h0, hs⟩ := m_edge hm (i := i) (by omega)
    rw [ht_succ' (by rw [m_len hm]; omega)]
    by_cases hc : (ψ i).hi = (ψ (i + 1)).hi
    · rw [hs.2 ((hi_add_of_ne _ _ h0).2 hc)]; simp only [sym, add_zero]; rw [← hc, ih]
    · have hns : w.getD i .skip ≠ .skip := fun h => hc ((hi_add_of_ne _ _ h0).1 (hs.1 h))
      have hsym : sym (w.getD i .skip) = 1 ∨ sym (w.getD i .skip) = -1 := by
        revert hns; cases w.getD i .skip <;> simp [sym]
      have : (ψ (i + 1)).hi = !(ψ i).hi := by
        revert hc; cases (ψ i).hi <;> cases (ψ (i + 1)).hi <;> simp
      have key : decide ((ht w i + sym (w.getD i .skip)) % 2 = 1) = !decide (ht w i % 2 = 1) := by
        rcases hsym with h | h <;> rw [h] <;> by_cases hh : ht w i % 2 = 1 <;> simp [hh] <;> omega
      rw [this, ih, key]
      cases (ψ 0).hi <;> cases decide (ht w i % 2 = 1) <;> rfl

theorem m_cls (hm : matchg [] (fanTrace T ψ) w = true) {p q : ℕ} (hp : p ≤ 2 * T + 4)
    (hq : q ≤ 2 * T + 4) (h : Rg w p q) : (ψ p).hi = (ψ q).hi := by
  rw [m_hi hm p hp, m_hi hm q hq, h.1]

theorem m_adj (hm : matchg [] (fanTrace T ψ) w = true) {i : ℕ} (hi : i < 2 * T + 4)
    (h : (ψ i).hi = (ψ (i + 1)).hi) : Rg w i (i + 1) :=
  ⟨(m_ht_eq hm hi h).symm, fun t h1 h2 => by
    rcases (show t = i ∨ t = i + 1 by omega) with rfl | rfl
    · exact le_rfl
    · rw [m_ht_eq hm hi h]⟩

theorem m_nonneg (hm : matchg [] (fanTrace T ψ) w = true) {t : ℕ} (ht' : t ≤ 2 * T + 4) :
    0 ≤ ht w t := by
  have := (matchg_ht [] _ w hm).1 t (by rw [m_len hm]; exact ht'); simpa using this

theorem m_wrap (hm : matchg [] (fanTrace T ψ) w = true) : Rg w 0 (2 * T + 4) := by
  have h := (matchg_ht [] _ w hm).2
  rw [m_len hm] at h
  have h' : ht w (2 * T + 4) = 0 := by simpa using h
  refine ⟨by rw [h']; simp [ht], fun t h1 h2 => ?_⟩
  simp only [ht, List.take_zero, List.map_nil, List.sum_nil]
  exact m_nonneg hm (by omega)

/-- **Flipping regions.** A `δ` constant on regions flips the ring coloring into another one whose
trace matches the same chromogram. -/
theorem m_flip (hm : matchg [] (fanTrace T ψ) w = true) (δ : ℕ → Bool)
    (hδ : ∀ p q, p ≤ 2 * T + 4 → q ≤ 2 * T + 4 → Rg w p q → δ p = δ q) :
    matchg [] (fanTrace T (flip ψ δ)) w = true := by
  rw [fanTrace_flip]
  exact matchg_flip hm δ fun p q hpq hq h =>
    hδ p q (by rw [m_len hm] at hq; omega) (by rw [m_len hm] at hq; omega) (Rg.of_SR hpq h)

theorem m_proper (hm : matchg [] (fanTrace T ψ) w = true) {i : ℕ} (hi : i < 2 * T + 4) :
    ψ i ≠ ψ (i + 1) := by
  intro h; apply (m_edge hm hi).1; rw [h, add_self]

end Match

/-! ### Normalised compatible colorings -/

section Norm

variable {T : ℕ} {ψ : ℕ → Color}

/-- Lemma M from properness: a proper ring coloring with the cc* pattern and `r_0 ≠ r_2`
extends. -/
theorem ext_M' (hT : 1 ≤ T) (hwrap : ψ (2 * T + 4) = ψ 0)
    (hpr : ∀ i < 2 * T + 4, ψ i ≠ ψ (i + 1)) (hz : ∀ t < T, ψ (2 * t + 4) = 0)
    (h2 : ψ 2 = ψ 0) (h0 : ψ 0 ≠ 0) (hxy : ψ 1 ≠ ψ 3) : Ext T ψ := by
  have z0 : ψ 4 = 0 := hz 0 (by omega)
  have zT : ψ (2 * T + 2) = 0 := by
    have := hz (T - 1) (by omega); rwa [show 2 * (T - 1) + 4 = 2 * T + 2 by omega] at this
  refine ext_M hT h0 h2 (fun h => hpr 0 (by omega) h.symm) (fun h => hpr 3 (by omega) (by rw [h, z0]))
    (fun h => hpr 2 (by omega) (by rw [h2, h])) hxy hz
    (fun t ht h => hpr (2 * t + 3) (by omega) (by rw [h, show 2 * t + 3 + 1 = 2 * t + 4 by omega, hz t ht]))
    (fun h => hpr (2 * T + 2) (by omega) (by rw [zT, h]))
    (fun h => hpr (2 * T + 3) (by omega) (by rw [h, show 2 * T + 3 + 1 = 2 * T + 4 by omega, hwrap]))

theorem c_zero (hc : Compat T ψ) (h4 : ψ 4 = 0) : ∀ t < T, ψ (2 * t + 4) = 0 :=
  fun t ht => (hc.odd t ht).trans h4

end Norm

/-! ### Level 1: `r_0 = r_2`, and `h_1` or an even `r_j` has the fourth color -/

/-- `r_0 ≠ r_2`. -/
def L0 (ψ : ℕ → Color) : Prop := ψ 1 ≠ ψ 3

/-- `r_0 = r_2` and `b = y` or `b` is some even `r_j`, `j ≥ 4`. -/
def L1 (T : ℕ) (ψ : ℕ → Color) : Prop :=
  ψ 1 = ψ 3 ∧ (ψ (2 * T + 3) = ψ 3 ∨ ∃ t, 1 ≤ t ∧ t < T ∧ ψ (2 * t + 3) = ψ (2 * T + 3))

theorem flip_of_not {ψ : ℕ → Color} {δ : ℕ → Bool} {i : ℕ} (h : δ i = false) :
    flip ψ δ i = ψ i := by simp [flip, h]

theorem flip_of {ψ : ℕ → Color} {δ : ℕ → Bool} {i : ℕ} (h : δ i = true) :
    flip ψ δ i = ψ i + c1 := by simp [flip, h]

theorem hi_c2c3 : ∀ x : Color, x.hi = true ↔ (x = c2 ∨ x = c3) := by decide
theorem nhi_c0c1 : ∀ x : Color, x.hi = false ↔ (x = 0 ∨ x = c1) := by decide

/-- The flip of the region of `p`, as a `δ`. -/
noncomputable def regOf (w : Chromogram) (p : ℕ) : ℕ → Bool :=
  fun i => @decide (Rg w p i) (Classical.dec _)

theorem regOf_resp {w : Chromogram} {p : ℕ} :
    ∀ q r, Rg w q r → regOf w p q = regOf w p r := by
  intro q r h
  simp only [regOf]
  apply decide_eq_decide.2
  exact ⟨fun h' => h'.trans h, fun h' => h'.trans h.symm⟩

theorem regOf_true {w : Chromogram} {p i : ℕ} : regOf w p i = true ↔ Rg w p i := by
  simp [regOf]

theorem level1 {T : ℕ} (hT : 1 ≤ T) {ψ : ℕ → Color} {w : Chromogram} (hc : Compat T ψ)
    (h4 : ψ 4 = 0) (ha : ψ 0 = c1) (hL1 : L1 T ψ)
    (hm : matchg [] (fanTrace T ψ) w = true) :
    ∃ ψ', ψ' (2 * T + 4) = ψ' 0 ∧ matchg [] (fanTrace T ψ') w = true ∧ Ext T ψ' := by
  have hz := c_zero hc h4
  have hy : ψ 3 = c2 ∨ ψ 3 = c3 := by
    have h1 := hc.proper 2 (by omega); have h2 := hc.proper 3 (by omega)
    rw [hc.r1, ha] at h1; rw [h4] at h2
    revert h1 h2; generalize ψ 3 = y; revert y; decide
  have hyhi : (ψ 3).hi = true := (hi_c2c3 _).2 hy
  have hahi : (ψ 0).hi = false := by rw [ha]; rfl
  by_cases h13 : Rg w 1 3
  · -- same region: recolor `r_1` alone
    have hδ : ∀ i ≤ 2 * T + 3, (regOf w 2) i = true ↔ i = 2 := by
      intro i hi
      rw [regOf_true]
      refine ⟨fun h => ?_, fun h => h ▸ Rg.refl w 2⟩
      by_contra hne
      have hcl := m_cls hm (by omega) (by omega) h
      rw [hc.r1, ha] at hcl
      rcases (show i = 0 ∨ i = 1 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl | rfl | rfl | hi4
      · have h01 := Rg.noncross (by omega) (by omega) (by omega) h.symm h13
        have := m_cls hm (by omega) (by omega) h01
        rw [ha, hL1.1, hyhi] at this; exact absurd this (by decide)
      · rw [hL1.1, hyhi] at hcl; exact absurd hcl (by decide)
      · rw [hyhi] at hcl; exact absurd hcl (by decide)
      · have h12 := Rg.noncross (p := 1) (q := 2) (r := 3) (s := i) (by omega) (by omega)
          (by omega) h13 h
        have := m_cls hm (by omega) (by omega) h12
        rw [hL1.1, hyhi, hc.r1, hahi] at this; exact absurd this (by decide)
    have hδk : (regOf w 2) (2 * T + 4) = false := by
      have := regOf_resp (w := w) (p := 2) _ _ (m_wrap hm)
      rw [← this]; exact Bool.eq_false_iff.2 fun h => by
        have := (hδ 0 (by omega)).1 h; omega
    have e : ∀ i ≤ 2 * T + 3, i ≠ 2 → (flip ψ (regOf w 2)) i = ψ i := fun i hi hne =>
      flip_of_not (Bool.eq_false_iff.2 fun h => hne ((hδ i hi).1 h))
    have e2 : (flip ψ (regOf w 2)) 2 = 0 := by rw [flip_of ((hδ 2 (by omega)).2 rfl), hc.r1, ha]; rfl
    refine ⟨(flip ψ (regOf w 2)), ?_, m_flip hm (regOf w 2) fun p q _ _ h => regOf_resp p q h, ?_⟩
    · rw [flip_of_not hδk, e 0 (by omega) (by omega), hc.wrap]
    · have hb : ψ (2 * T + 3) = c2 ∨ ψ (2 * T + 3) = c3 := by
        have h1 := hc.proper (2 * T + 3) (by omega)
        rw [show 2 * T + 3 + 1 = 2 * T + 4 by omega, hc.wrap, ha] at h1
        have h2 := hc.h1; rw [h4] at h2
        revert h1 h2; generalize ψ (2 * T + 3) = y; revert y; decide
      refine ext_3 hT (by rw [e 0 (by omega) (by omega), ha]) e2
        (by rw [e 3 (by omega) (by omega)]; exact hy)
        (by rw [e 1 (by omega) (by omega), e 3 (by omega) (by omega)]; exact hL1.1)
        (fun t ht => by rw [e _ (by omega) (by omega)]; exact hz t ht)
        (fun t ht => by
          rw [e _ (by omega) (by omega)]; intro h
          exact hc.proper (2 * t + 3) (by omega) (by rw [h, show 2 * t + 3 + 1 = 2 * t + 4 by omega,
            hz t ht]))
        (by rw [e _ (by omega) (by omega)]; exact hb) ?_
      rw [e (2 * T + 3) (by omega) (by omega), e 3 (by omega) (by omega)]
      rcases hL1.2 with h | ⟨t, h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, h1, h2, by rw [e _ (by omega) (by omega)]; exact h3⟩
  · -- different regions: flip the region of `r_0`
    have hcls : ∀ i ≤ 2 * T + 4, (regOf w 1) i = true → (ψ i).hi = true := fun i hi h => by
      rw [← m_cls hm (by omega) hi (regOf_true.1 h), hL1.1, hyhi]
    have keep : ∀ i ≤ 2 * T + 4, (ψ i).hi = false → flip ψ (regOf w 1) i = ψ i := fun i hi h =>
      flip_of_not (Bool.eq_false_iff.2 fun h' => by rw [hcls i hi h'] at h; exact absurd h (by decide))
    have hm' := m_flip hm (regOf w 1) fun p q _ _ h => regOf_resp p q h
    have k0 : (flip ψ (regOf w 1)) 0 = ψ 0 := keep 0 (by omega) hahi
    refine ⟨(flip ψ (regOf w 1)), ?_, hm', ?_⟩
    · rw [flip_of_not (Bool.eq_false_iff.2 fun h => ?_), k0, hc.wrap]
      have := regOf_resp (w := w) (p := 1) _ _ (m_wrap hm)
      rw [← this] at h
      have := hcls 0 (by omega) h; rw [hahi] at this; exact absurd this (by decide)
    · refine ext_M' hT ?_ (fun i hi => m_proper hm' hi) (fun t ht => ?_) ?_ ?_ ?_
      · rw [flip_of_not (Bool.eq_false_iff.2 fun h => ?_), k0, hc.wrap]
        have := regOf_resp (w := w) (p := 1) _ _ (m_wrap hm)
        rw [← this] at h
        have := hcls 0 (by omega) h; rw [hahi] at this; exact absurd this (by decide)
      · rw [keep _ (by omega) (by rw [hz t ht]; rfl), hz t ht]
      · rw [keep 2 (by omega) (by rw [hc.r1, hahi]), k0, hc.r1]
      · rw [k0, ha]; decide
      · rw [flip_of (regOf_true.2 (Rg.refl w 1)),
          flip_of_not (Bool.eq_false_iff.2 fun h => h13 (regOf_true.1 h)), hL1.1]
        generalize ψ 3 = y; revert y; decide

/-! ### Level 2, case C -/

theorem chain_X {T : ℕ} {ψ : ℕ → Color} {w : Chromogram}
    (hm : matchg [] (fanTrace T ψ) w = true) {p : ℕ} :
    ∀ r, p ≤ r → r < 2 * T + 4 → (∀ i, p ≤ i → i ≤ r → (ψ i).hi = false) → Rg w p r
  | r, hpr, hr, h => by
    induction r with
    | zero => obtain rfl : p = 0 := by omega
              exact Rg.refl w 0
    | succ r ih =>
      rcases (show p = r + 1 ∨ p ≤ r by omega) with rfl | hp
      · exact Rg.refl w _
      · exact (ih hp (by omega) fun i h1 h2 => h i h1 (by omega)).trans
          (m_adj hm (by omega) (by rw [h r hp (by omega), h (r + 1) (by omega) le_rfl]))

/-- a-evens in the `{a, b}`-region of `r_1` (`E_1`) and of `h_2` (`E_0`). -/
def E1p (T : ℕ) (ψ : ℕ → Color) (w : Chromogram) (a : Color) (t : ℕ) : Prop :=
  1 ≤ t ∧ t < T ∧ ψ (2 * t + 3) = a ∧ Rg w (2 * t + 3) 2

def E0p (T : ℕ) (ψ : ℕ → Color) (w : Chromogram) (a : Color) (t : ℕ) : Prop :=
  1 ≤ t ∧ t < T ∧ ψ (2 * t + 3) = a ∧ Rg w (2 * t + 3) 0

theorem caseC {T : ℕ} (hT : 1 ≤ T) {ψ : ℕ → Color} {w : Chromogram} (hc : Compat T ψ)
    (h4 : ψ 4 = 0) {a : Color} (ha : a = c2 ∨ a = c3) (h0 : ψ 0 = a) (h1 : ψ 1 = c1)
    (h3 : ψ 3 = c1) (hb : ψ (2 * T + 3) = a + c1)
    (hs : ∀ t, 1 ≤ t → t < T → ψ (2 * t + 3) = a ∨ ψ (2 * t + 3) = c1)
    (hm : matchg [] (fanTrace T ψ) w = true)
    (hnA : ∃ q, q ≤ 2 * T + 3 ∧ q ≠ 1 ∧ Rg w 1 q)
    (hnB : ∀ t, 1 ≤ t → t < T → ψ (2 * t + 3) = a → Rg w (2 * t + 3) 0 ∨ Rg w (2 * t + 3) 2) :
    ∃ ψ', ψ' (2 * T + 4) = ψ' 0 ∧ matchg [] (fanTrace T ψ') w = true ∧ Ext T ψ' := by
  classical
  have hz := c_zero hc h4
  have hahi : a.hi = true := (hi_c2c3 a).2 ha
  have hbhi : (a + c1).hi = true := by rcases ha with rfl | rfl <;> rfl
  -- color classes of the ring positions
  have hiX : ∀ i ≤ 2 * T + 4, (ψ i).hi = false → ∀ j ≤ 2 * T + 4, Rg w i j → (ψ j).hi = false :=
    fun i hi h j hj hr => by rw [← m_cls hm hi hj hr, h]
  have hi0 : (ψ 0).hi = true := by rw [h0, hahi]
  have hi1 : (ψ 1).hi = false := by rw [h1]; rfl
  have hi2 : (ψ 2).hi = true := by rw [hc.r1, hi0]
  have hiT : (ψ (2 * T + 3)).hi = true := by rw [hb, hbhi]
  have hR0T : Rg w 0 (2 * T + 3) :=
    (m_wrap hm).trans (m_adj hm (by omega) (by rw [show 2 * T + 3 + 1 = 2 * T + 4 by omega, hc.wrap,
      hiT, hi0])).symm
  -- (1) the regions of `h_2` and `r_1` differ
  have h02 : ¬ Rg w 0 2 := by
    intro h
    obtain ⟨q, hq, hq1, hr⟩ := hnA
    have hqX := hiX 1 (by omega) hi1 q (by omega) hr
    have hq3 : 3 ≤ q := by
      rcases (show q = 0 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | h'
      · rw [hi0] at hqX; exact absurd hqX (by decide)
      · rw [hi2] at hqX; exact absurd hqX (by decide)
      · exact h'
    have := m_cls hm (by omega) (by omega) (Rg.noncross (p := 0) (q := 1) (r := 2) (s := q)
      (by omega) (by omega) (by omega) h hr)
    rw [hi0, hi1] at this; exact absurd this (by decide)
  -- (2) the a-evens of `E_1` come before those of `E_0`
  have hord : ∀ t0 t1, E0p T ψ w a t0 → E1p T ψ w a t1 → t1 < t0 := by
    intro t0 t1 ⟨_, _, _, r0⟩ ⟨_, _, _, r1⟩
    by_contra hlt
    rcases (show t0 = t1 ∨ t0 < t1 by omega) with rfl | hlt'
    · exact h02 (r0.symm.trans r1)
    · exact h02 (Rg.noncross (p := 0) (q := 2) (r := 2 * t0 + 3) (s := 2 * t1 + 3) (by omega)
        (by omega) (by omega) r0.symm r1.symm)
  -- `l` and `u`
  set hasE1 : Prop := ∃ t, E1p T ψ w a t with hhasE1
  set tl := Nat.findGreatest (E1p T ψ w a) T with htl
  have hE1tl : hasE1 → E1p T ψ w a tl := fun ⟨t, ht⟩ => Nat.findGreatest_spec (m := t)
    (le_of_lt ht.2.1) ht
  have hE1le : ∀ t, E1p T ψ w a t → t ≤ tl := fun t ht => Nat.le_findGreatest (le_of_lt ht.2.1) ht
  set tu := if h : ∃ t, E0p T ψ w a t then Nat.find h else T with htu
  have hE0tu : ∀ h : ∃ t, E0p T ψ w a t, E0p T ψ w a tu := fun h => by
    rw [htu, dif_pos h]; exact Nat.find_spec h
  have hE0le : ∀ t, E0p T ψ w a t → tu ≤ t := fun t ht => by
    rw [htu, dif_pos ⟨t, ht⟩]; exact Nat.find_min' _ ht
  have htuT : tu ≤ T ∧ 1 ≤ tu := by
    by_cases h : ∃ t, E0p T ψ w a t
    · have := hE0tu h; exact ⟨by have := this.2.1; omega, this.1⟩
    · rw [htu, dif_neg h]; exact ⟨le_rfl, hT⟩
  have htlu : hasE1 → tl < tu := fun h => by
    by_cases h' : ∃ t, E0p T ψ w a t
    · exact hord _ _ (hE0tu h') (hE1tl h)
    · rw [htu, dif_neg h']; exact (hE1tl h).2.1
  have htl1 : hasE1 → 1 ≤ tl := fun h => (hE1tl h).1
  -- the window `W = (l, u)`
  set W : ℕ → Prop := fun i => (hasE1 → 2 * tl + 3 < i) ∧ 2 < i ∧ i < 2 * tu + 3 with hW
  -- (3) the region of `r_0` meets the ring only in `r_0` and `W`
  have hq : ∀ q ≤ 2 * T + 3, Rg w 1 q → q ≠ 1 → W q := by
    intro q hq hr hq1
    have hqX := hiX 1 (by omega) hi1 q (by omega) hr
    have hq3 : 3 ≤ q := by
      rcases (show q = 0 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | h'
      · rw [hi0] at hqX; exact absurd hqX (by decide)
      · rw [hi2] at hqX; exact absurd hqX (by decide)
      · exact h'
    refine ⟨fun h => ?_, by omega, ?_⟩
    · by_contra hle
      have hE := hE1tl h
      have hne : q ≠ 2 * tl + 3 := fun he => by
        rw [he, hE.2.2.1, hahi] at hqX; exact absurd hqX (by decide)
      have := m_cls hm (by omega) (by omega) (Rg.noncross (p := 1) (q := 2) (r := q)
        (s := 2 * tl + 3) (by omega) (by omega) (by omega) hr hE.2.2.2.symm)
      rw [hi1, hi2] at this; exact absurd this (by decide)
    · by_contra hle
      by_cases h' : ∃ t, E0p T ψ w a t
      · have hE := hE0tu h'
        have hne : q ≠ 2 * tu + 3 := fun he => by
          rw [he, hE.2.2.1, hahi] at hqX; exact absurd hqX (by decide)
        have := m_cls hm (by omega) (by omega) (Rg.noncross (p := 0) (q := 1) (r := 2 * tu + 3)
          (s := q) (by omega) (by omega) (by omega) hE.2.2.2.symm hr)
        rw [hi0, hi1] at this; exact absurd this (by decide)
      · rw [htu, dif_neg h'] at hle
        have : q = 2 * T + 3 := by omega
        rw [this, hiT] at hqX; exact absurd hqX (by decide)
  -- (4) `W` is colored `0, g`
  have hWX : ∀ i, W i → (ψ i).hi = false := by
    intro i ⟨hl, h2', hu⟩
    rcases Nat.even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
    · -- even position `2t + 4`: an odd `r_j`, colored `0`
      have := hz (r - 2) (by omega)
      rw [show 2 * (r - 2) + 4 = i by omega] at this; rw [this]; rfl
    · rcases (show i = 3 ∨ 5 ≤ i by omega) with rfl | hi5
      · rw [h3]; rfl
      · -- odd position `2t + 3`, `t ≥ 1`: an even `r_j`, colored `a` or `g`
        have ht := hs (r - 1) (by omega) (by omega)
        rw [show 2 * (r - 1) + 3 = i by omega] at ht
        rcases ht with ht | ht
        · exfalso
          rcases hnB (r - 1) (by omega) (by omega) (by rw [show 2 * (r - 1) + 3 = i by omega]; exact ht)
            with h' | h'
          · have := hE0le (r - 1) ⟨by omega, by omega,
              (by rw [show 2 * (r - 1) + 3 = i by omega]; exact ht), h'⟩
            omega
          · have hE1 : E1p T ψ w a (r - 1) := ⟨by omega, by omega,
              (by rw [show 2 * (r - 1) + 3 = i by omega]; exact ht), h'⟩
            have := hE1le _ hE1
            have := hl ⟨_, hE1⟩
            omega
        · rw [ht]; rfl
  -- (5) all of `W` is in the region of `r_0`
  have hW1 : ∀ i, W i → Rg w 1 i := by
    obtain ⟨q, hqT, hq1, hrq⟩ := hnA
    have hWq := hq q hqT hrq hq1
    intro i hWi
    have hlo : ∀ j, min q i ≤ j → j ≤ max q i → W j := fun j h1 h2 =>
      ⟨fun h => by have := hWq.1 h; have := hWi.1 h; omega, by omega, by omega⟩
    have hc' := chain_X hm (p := min q i) (max q i) (by omega)
      (by have := hWq.2.2; have := hWi.2.2; omega) fun j h1 h2 => hWX j (hlo j h1 h2)
    have hqi : Rg w q i := by
      rcases le_total q i with h | h
      · rwa [min_eq_left h, max_eq_right h] at hc'
      · rw [min_eq_right h, max_eq_left h] at hc'; exact hc'.symm
    exact hrq.trans hqi
  -- (6) the region of `r_0` on the ring
  have hcl1 : ∀ i ≤ 2 * T + 4, Rg w 1 i → i = 1 ∨ W i := by
    intro i hi hr
    rcases (show i ≤ 2 * T + 3 ∨ i = 2 * T + 4 by omega) with h | rfl
    · by_cases h1' : i = 1
      · exact Or.inl h1'
      · exact Or.inr (hq i h hr h1')
    · have := m_cls hm (by omega) (by omega) (hr.trans (m_wrap hm).symm)
      rw [hi1, hi0] at this; exact absurd this (by decide)
  -- (7) the region of `r_1` on the ring
  have hcl2 : ∀ i ≤ 2 * T + 4, Rg w 2 i → i = 2 ∨ ∃ t, i = 2 * t + 3 ∧ E1p T ψ w a t := by
    intro i hi hr
    have hY : (ψ i).hi = true := by rw [← m_cls hm (by omega) hi hr, hi2]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 2 * T + 3 ∨ i = 2 * T + 4 ∨
      (4 ≤ i ∧ i ≤ 2 * T + 2) by omega) with rfl | rfl | rfl | rfl | rfl | rfl | ⟨hi4, hi'⟩
    · exact absurd hr.symm h02
    · rw [hi1] at hY; exact absurd hY (by decide)
    · exact Or.inl rfl
    · rw [h3] at hY; exact absurd hY (by decide)
    · exact absurd ((hR0T.trans hr.symm)) h02
    · exact absurd ((m_wrap hm).trans hr.symm) h02
    · rcases Nat.even_or_odd i with ⟨r, hr'⟩ | ⟨r, hr'⟩
      · have := hz (r - 2) (by omega)
        rw [show 2 * (r - 2) + 4 = i by omega] at this; rw [this] at hY; exact absurd hY (by decide)
      · have ht := hs (r - 1) (by omega) (by omega)
        rw [show 2 * (r - 1) + 3 = i by omega] at ht
        rcases ht with ht | ht
        · rcases hnB (r - 1) (by omega) (by omega) (by rw [show 2 * (r - 1) + 3 = i by omega]; exact ht)
            with h' | h'
          · rw [show 2 * (r - 1) + 3 = i by omega] at h'
            exact absurd (h'.symm.trans hr.symm |>.symm |>.symm |> fun x => (hr.trans h').symm) h02
          · exact Or.inr ⟨r - 1, by omega, by omega, by omega,
              (by rw [show 2 * (r - 1) + 3 = i by omega]; exact ht), h'⟩
        · rw [ht] at hY; exact absurd hY (by decide)
  -- the two swaps
  have hresp : ∀ p q, p ≤ 2 * T + 4 → q ≤ 2 * T + 4 → Rg w p q →
      (regOf w 1 p || (decide hasE1 && regOf w 2 p)) =
        (regOf w 1 q || (decide hasE1 && regOf w 2 q)) := fun p q _ _ h => by
    rw [regOf_resp (p := 1) p q h, regOf_resp (p := 2) p q h]
  have hm' := m_flip hm _ hresp
  set δ : ℕ → Bool := fun i => regOf w 1 i || (decide hasE1 && regOf w 2 i) with hδ
  have hδi : ∀ i ≤ 2 * T + 4, δ i = true ↔
      ((i = 1 ∨ W i) ∨ (hasE1 ∧ (i = 2 ∨ ∃ t, i = 2 * t + 3 ∧ E1p T ψ w a t))) := by
    intro i hi
    simp only [hδ, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, regOf_true]
    constructor
    · rintro (h | ⟨hE, h⟩)
      · exact Or.inl (hcl1 i hi h)
      · exact Or.inr ⟨hE, hcl2 i hi h⟩
    · rintro ((rfl | h) | ⟨hE, rfl | ⟨t, rfl, ht⟩⟩)
      · exact Or.inl (Rg.refl w 1)
      · exact Or.inl (hW1 i h)
      · exact Or.inr ⟨hE, Rg.refl w 2⟩
      · exact Or.inr ⟨hE, ht.2.2.2.symm⟩
  have hfl : ∀ i ≤ 2 * T + 4, flip ψ δ i = if ((i = 1 ∨ W i) ∨
      (hasE1 ∧ (i = 2 ∨ ∃ t, i = 2 * t + 3 ∧ E1p T ψ w a t))) then ψ i + c1 else ψ i := by
    intro i hi
    by_cases h : ((i = 1 ∨ W i) ∨ (hasE1 ∧ (i = 2 ∨ ∃ t, i = 2 * t + 3 ∧ E1p T ψ w a t)))
    · rw [if_pos h, flip_of ((hδi i hi).2 h)]
    · rw [if_neg h, flip_of_not (Bool.eq_false_iff.2 fun h' => h ((hδi i hi).1 h'))]
  have hW0 : ¬ W 0 := fun h => by have := h.2.1; omega
  have hWT : ∀ i, 2 * T + 3 ≤ i → ¬ W i := fun i hi h => by have := h.2.2; omega
  have hE1T : ∀ t, E1p T ψ w a t → t < T := fun t h => h.2.1
  have v0 : flip ψ δ 0 = a := by
    rw [hfl 0 (by omega), if_neg, h0]
    rintro ((h | h) | ⟨-, h | ⟨t, h, -⟩⟩) <;> first | omega | exact hW0 h
  have v1 : flip ψ δ 1 = 0 := by rw [hfl 1 (by omega), if_pos (Or.inl (Or.inl rfl)), h1]; rfl
  have v2 : flip ψ δ 2 = if hasE1 then a + c1 else a := by
    rw [hfl 2 (by omega), hc.r1, h0]
    by_cases hE : hasE1
    · rw [if_pos (Or.inr ⟨hE, Or.inl rfl⟩), if_pos hE]
    · rw [if_neg, if_neg hE]
      rintro ((h | h) | ⟨h, -⟩)
      · omega
      · have := h.2.1; omega
      · exact hE h
  have vT : flip ψ δ (2 * T + 3) = a + c1 := by
    rw [hfl _ (by omega), if_neg, hb]
    rintro ((h | h) | ⟨-, h | ⟨t, h, ht⟩⟩)
    · omega
    · exact hWT _ le_rfl h
    · omega
    · have := hE1T t ht; omega
  have vK : flip ψ δ (2 * T + 4) = flip ψ δ 0 := by
    rw [v0, hfl _ (by omega), if_neg, hc.wrap, h0]
    rintro ((h | h) | ⟨-, h | ⟨t, h, ht⟩⟩)
    · omega
    · exact hWT _ (by omega) h
    · omega
    · omega
  -- the pairs `(r_{2t+2}, r_{2t+3})` after the swaps
  have v4 : ∀ t < T, flip ψ δ (2 * t + 4) = if ((hasE1 → tl ≤ t) ∧ t < tu) then c1 else 0 := by
    intro t ht
    rw [hfl _ (by omega), hz t ht]
    by_cases hc' : (hasE1 → tl ≤ t) ∧ t < tu
    · rw [if_pos hc', if_pos (Or.inl (Or.inr ⟨fun h => by have := hc'.1 h; omega, by omega,
        by have := hc'.2; omega⟩))]; rfl
    · rw [if_neg hc', if_neg]
      rintro ((h | h) | ⟨-, h | ⟨t', h, -⟩⟩)
      · omega
      · exact hc' ⟨fun h' => by have := h.1 h'; omega, by have := h.2.2; omega⟩
      · omega
      · omega
  have v3 : ∀ t < T, flip ψ δ (2 * t + 3) =
      if (((hasE1 → tl < t) ∧ t < tu) ∨ (hasE1 ∧ E1p T ψ w a t)) then ψ (2 * t + 3) + c1
      else ψ (2 * t + 3) := by
    intro t ht
    rw [hfl _ (by omega)]
    have : ((2 * t + 3 = 1 ∨ W (2 * t + 3)) ∨
        (hasE1 ∧ (2 * t + 3 = 2 ∨ ∃ t', 2 * t + 3 = 2 * t' + 3 ∧ E1p T ψ w a t'))) ↔
        (((hasE1 → tl < t) ∧ t < tu) ∨ (hasE1 ∧ E1p T ψ w a t)) := by
      constructor
      · rintro ((h | h) | ⟨hE, h | ⟨t', h, ht'⟩⟩)
        · omega
        · exact Or.inl ⟨fun h' => by have := h.1 h'; omega, by have := h.2.2; omega⟩
        · omega
        · obtain rfl : t' = t := by omega
          exact Or.inr ⟨hE, ht'⟩
      · rintro (⟨h1', h2'⟩ | ⟨hE, h⟩)
        · exact Or.inl (Or.inr ⟨fun h => by have := h1' h; omega, by omega, by omega⟩)
        · exact Or.inr ⟨hE, Or.inr ⟨t, rfl, h⟩⟩
    by_cases hc' : (((hasE1 → tl < t) ∧ t < tu) ∨ (hasE1 ∧ E1p T ψ w a t))
    · rw [if_pos (this.2 hc'), if_pos hc']
    · rw [if_neg (fun h => hc' (this.1 h)), if_neg hc']
  have hodd' : ∀ t < T, ψ (2 * t + 3) = a ∨ ψ (2 * t + 3) = c1 := fun t ht => by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · exact Or.inr h3
    · exact hs t h ht
  have hWc : ∀ t < T, ((hasE1 → tl < t) ∧ t < tu) → ψ (2 * t + 3) = c1 := fun t ht h => by
    have hX := hWX (2 * t + 3) ⟨fun h' => by have := h.1 h'; omega, by omega, by omega⟩
    rcases hodd' t ht with h' | h'
    · rw [h', hahi] at hX; exact absurd hX (by decide)
    · exact h'
  have hnotA : ∀ t, 1 ≤ t → t < T → ψ (2 * t + 3) = a → ¬ E1p T ψ w a t → tu ≤ t :=
    fun t h1' h2' h3' h4' => by
      rcases hnB t h1' h2' h3' with h | h
      · exact hE0le t ⟨h1', h2', h3', h⟩
      · exact absurd ⟨h1', h2', h3', h⟩ h4'
  have htuA : tu < T → ψ (2 * tu + 3) = a := fun h => by
    by_cases h' : ∃ t, E0p T ψ w a t
    · exact (hE0tu h').2.2.1
    · rw [htu, dif_neg h'] at h; omega
  have hac : a ≠ c1 := by rcases ha with rfl | rfl <;> decide
  -- the phases
  set ph : ℕ → Fin 5 := fun t => if hasE1 then (if t = 0 then 1 else if t ≤ tl then 2 else
    if t ≤ tu then 3 else 4) else (if t = 0 then 0 else if t ≤ tu then 3 else 4) with hph
  refine ⟨flip ψ δ, vK, hm', ext_C ha v0 v1 ?_ vT ph ?_ ?_ ?_⟩
  · rw [v2]; by_cases hE : hasE1
    · rw [if_pos hE]; exact Or.inr rfl
    · rw [if_neg hE]; exact Or.inl rfl
  · rw [v2]; by_cases hE : hasE1
    · have : a + c1 ≠ a := by rcases ha with rfl | rfl <;> decide
      simp [hph, hE, this]
    · simp [hph, hE]
  · intro t ht
    rw [v3 t ht, v4 t ht]
    by_cases hE : hasE1
    · have hlu := htlu hE
      have hl1 := htl1 hE
      have hEtl := hE1tl hE
      rcases (show t < tl ∨ t = tl ∨ (tl < t ∧ t < tu) ∨ t = tu ∨ tu < t by omega) with
        h | rfl | h | rfl | h
      · have hn1 : ¬ ((hasE1 → tl < t) ∧ t < tu) := fun h' => by have := h'.1 hE; omega
        have hn2 : ¬ ((hasE1 → tl ≤ t) ∧ t < tu) := fun h' => by have := h'.1 hE; omega
        rw [if_neg hn2]
        by_cases hE1 : E1p T ψ w a t
        · rw [if_pos (Or.inr ⟨hE, hE1⟩), hE1.2.2.1]
          have : t ≠ 0 := by have := hE1.1; omega
          simp only [hph, if_pos hE, if_neg this, if_pos (show t ≤ tl by omega),
            if_neg (show t + 1 ≠ 0 by omega), if_pos (show t + 1 ≤ tl by omega)]
          rcases ha with rfl | rfl <;> decide
        · rw [if_neg (fun h' => h'.elim hn1 fun h'' => hE1 h''.2)]
          have hv : ψ (2 * t + 3) = c1 := by
            rcases Nat.eq_zero_or_pos t with rfl | ht0
            · exact h3
            · rcases hs t ht0 ht with h' | h'
              · have := hnotA t ht0 ht h' hE1; omega
              · exact h'
          rw [hv]
          rcases Nat.eq_zero_or_pos t with rfl | ht0
          · simp only [hph, if_pos hE, if_pos (show (0 : ℕ) = 0 from rfl),
              if_neg (show (0 : ℕ) + 1 ≠ 0 by omega), if_pos (show 0 + 1 ≤ tl by omega)]
            rcases ha with rfl | rfl <;> decide
          · simp only [hph, if_pos hE, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ tl by omega),
              if_neg (show t + 1 ≠ 0 by omega), if_pos (show t + 1 ≤ tl by omega)]
            rcases ha with rfl | rfl <;> decide
      · rw [if_pos (Or.inr ⟨hE, hEtl⟩), hEtl.2.2.1, if_pos ⟨fun _ => le_rfl, hlu⟩]
        simp only [hph, if_pos hE, if_neg (show tl ≠ 0 by omega), if_pos (le_refl tl),
          if_neg (show tl + 1 ≠ 0 by omega), if_neg (show ¬ tl + 1 ≤ tl by omega),
          if_pos (show tl + 1 ≤ tu by omega)]
        rcases ha with rfl | rfl <;> decide
      · rw [if_pos (Or.inl ⟨fun _ => h.1, h.2⟩), hWc t ht ⟨fun _ => h.1, h.2⟩,
          if_pos ⟨fun _ => by omega, h.2⟩]
        simp only [hph, if_pos hE, if_neg (show t ≠ 0 by omega), if_neg (show ¬ t ≤ tl by omega),
          if_pos (show t ≤ tu by omega), if_neg (show t + 1 ≠ 0 by omega),
          if_neg (show ¬ t + 1 ≤ tl by omega), if_pos (show t + 1 ≤ tu by omega)]
        rcases ha with rfl | rfl <;> decide
      · have hA := htuA ht
        have hnE1 : ¬ E1p T ψ w a tu := fun h' => by have := hE1le _ h'; omega
        rw [if_neg (fun h' => h'.elim (fun h'' => by omega) fun h'' => hnE1 h''.2),
          if_neg (fun h' => by omega), hA]
        simp only [hph, if_pos hE, if_neg (show tu ≠ 0 by omega), if_neg (show ¬ tu ≤ tl by omega),
          if_pos (le_refl tu), if_neg (show tu + 1 ≠ 0 by omega),
          if_neg (show ¬ tu + 1 ≤ tl by omega), if_neg (show ¬ tu + 1 ≤ tu by omega)]
        rcases ha with rfl | rfl <;> decide
      · have hnE1 : ¬ E1p T ψ w a t := fun h' => by have := hE1le _ h'; omega
        rw [if_neg (fun h' => h'.elim (fun h'' => by omega) fun h'' => hnE1 h''.2),
          if_neg (fun h' => by omega)]
        simp only [hph, if_pos hE, if_neg (show t ≠ 0 by omega), if_neg (show ¬ t ≤ tl by omega),
          if_neg (show ¬ t ≤ tu by omega), if_neg (show t + 1 ≠ 0 by omega),
          if_neg (show ¬ t + 1 ≤ tl by omega), if_neg (show ¬ t + 1 ≤ tu by omega)]
        rcases hodd' t ht with h' | h' <;> rw [h'] <;> rcases ha with rfl | rfl <;> decide
    · have hnE : ∀ t, ¬ (hasE1 ∧ E1p T ψ w a t) := fun t h => hE h.1
      rcases (show t < tu ∨ t = tu ∨ tu < t by omega) with h | rfl | h
      · rw [if_pos (Or.inl ⟨fun h' => absurd h' hE, h⟩), hWc t ht ⟨fun h' => absurd h' hE, h⟩,
          if_pos ⟨fun h' => absurd h' hE, h⟩]
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · simp only [hph, if_neg hE, if_pos (show (0 : ℕ) = 0 from rfl),
            if_neg (show (0 : ℕ) + 1 ≠ 0 by omega), if_pos (show 0 + 1 ≤ tu by omega)]
          rcases ha with rfl | rfl <;> decide
        · simp only [hph, if_neg hE, if_neg (show t ≠ 0 by omega), if_pos (show t ≤ tu by omega),
            if_neg (show t + 1 ≠ 0 by omega), if_pos (show t + 1 ≤ tu by omega)]
          rcases ha with rfl | rfl <;> decide
      · rw [if_neg (fun h' => h'.elim (fun h'' => by omega) (hnE tu)), if_neg (fun h' => by omega),
          htuA ht]
        simp only [hph, if_neg hE, if_neg (show tu ≠ 0 by omega), if_pos (le_refl tu),
          if_neg (show tu + 1 ≠ 0 by omega), if_neg (show ¬ tu + 1 ≤ tu by omega)]
        rcases ha with rfl | rfl <;> decide
      · rw [if_neg (fun h' => h'.elim (fun h'' => by omega) (hnE t)), if_neg (fun h' => by omega)]
        simp only [hph, if_neg hE, if_neg (show t ≠ 0 by omega), if_neg (show ¬ t ≤ tu by omega),
          if_neg (show t + 1 ≠ 0 by omega), if_neg (show ¬ t + 1 ≤ tu by omega)]
        rcases hodd' t ht with h' | h' <;> rw [h'] <;> rcases ha with rfl | rfl <;> decide
  · by_cases hE : hasE1
    · have := htlu hE
      simp only [hph, if_pos hE, if_neg (show T ≠ 0 by omega), if_neg (show ¬ T ≤ tl by omega)]
      by_cases h : T ≤ tu
      · rw [if_pos h]; exact Or.inl rfl
      · rw [if_neg h]; exact Or.inr rfl
    · simp only [hph, if_neg hE, if_neg (show T ≠ 0 by omega)]
      by_cases h : T ≤ tu
      · rw [if_pos h]; exact Or.inl rfl
      · rw [if_neg h]; exact Or.inr rfl

/-! ### Level 2 -/

theorem level2 {T : ℕ} (hT : 1 ≤ T) {ψ : ℕ → Color} {w : Chromogram} (hc : Compat T ψ)
    (h4 : ψ 4 = 0) (h3 : ψ 3 = c1) (h13 : ψ 1 = ψ 3) (hnL1 : ¬ L1 T ψ)
    (hm : matchg [] (fanTrace T ψ) w = true) :
    ∃ ψ', ψ' (2 * T + 4) = ψ' 0 ∧ matchg [] (fanTrace T ψ') w = true ∧
      (Ext T ψ' ∨ (Compat T ψ' ∧ ψ' 4 = 0 ∧ L1 T ψ')) := by
  classical
  have hz := c_zero hc h4
  obtain ⟨a, ha'⟩ : ∃ a, ψ 0 = a := ⟨_, rfl⟩
  have ha : a = c2 ∨ a = c3 := by
    have e1 := hc.h2; rw [h4, ha'] at e1
    have e2 := hc.proper 2 (by omega); rw [hc.r1, h3, ha'] at e2
    have key : ∀ x : Color, x ≠ 0 → x ≠ c1 → x = c2 ∨ x = c3 := by decide
    exact key a e1 e2
  have hb : ψ (2 * T + 3) = a + c1 := by
    have e1 := hc.h1; rw [h4] at e1
    have e2 := hc.proper (2 * T + 3) (by omega)
    rw [show 2 * T + 3 + 1 = 2 * T + 4 by omega, hc.wrap, ha'] at e2
    have e3 : ψ (2 * T + 3) ≠ c1 := fun h => hnL1 ⟨h13, Or.inl (by rw [h, h3])⟩
    have key : ∀ x y : Color, (x = c2 ∨ x = c3) → y ≠ 0 → y ≠ x → y ≠ c1 → y = x + c1 := by decide
    exact key a _ ha e1 e2 e3
  have hs : ∀ t, 1 ≤ t → t < T → ψ (2 * t + 3) = a ∨ ψ (2 * t + 3) = c1 := by
    intro t ht1 ht
    have e1 := hc.proper (2 * t + 3) (by omega)
    rw [show 2 * t + 3 + 1 = 2 * t + 4 by omega, hz t ht] at e1
    have e2 : ψ (2 * t + 3) ≠ a + c1 := fun h => hnL1 ⟨h13, Or.inr ⟨t, ht1, ht, by rw [h, hb]⟩⟩
    have key : ∀ x y : Color, (x = c2 ∨ x = c3) → y ≠ 0 → y ≠ x + c1 → y = x ∨ y = c1 := by decide
    exact key a _ ha e1 e2
  have h1 : ψ 1 = c1 := h13.trans h3
  have hahi : a.hi = true := (hi_c2c3 a).2 ha
  have hi0 : (ψ 0).hi = true := by rw [ha']; exact hahi
  have hiT : (ψ (2 * T + 3)).hi = true := by rw [hb]; rcases ha with h | h <;> rw [h] <;> rfl
  have hR0T : Rg w 0 (2 * T + 3) :=
    (m_wrap hm).trans (m_adj hm (by omega) (by rw [show 2 * T + 3 + 1 = 2 * T + 4 by omega, hc.wrap,
      hiT, hi0])).symm
  by_cases hA : ∀ q, q ≤ 2 * T + 3 → Rg w 1 q → q = 1
  · -- case A: the `{0, g}`-region of `r_0` is `{r_0}`: recolor it `0`
    have hδ : ∀ i ≤ 2 * T + 3, regOf w 1 i = true ↔ i = 1 := fun i hi =>
      ⟨fun h => hA i hi (regOf_true.1 h), fun h => regOf_true.2 (h ▸ Rg.refl w 1)⟩
    have hk : regOf w 1 (2 * T + 4) = false := by
      rw [← regOf_resp (p := 1) _ _ (m_wrap hm)]
      exact Bool.eq_false_iff.2 fun h => by have := (hδ 0 (by omega)).1 h; omega
    have e : ∀ i ≤ 2 * T + 3, i ≠ 1 → flip ψ (regOf w 1) i = ψ i := fun i hi hne =>
      flip_of_not (Bool.eq_false_iff.2 fun h => hne ((hδ i hi).1 h))
    have hm' := m_flip hm (regOf w 1) fun p q _ _ h => regOf_resp p q h
    have hw : flip ψ (regOf w 1) (2 * T + 4) = flip ψ (regOf w 1) 0 := by
      rw [flip_of_not hk, e 0 (by omega) (by omega), hc.wrap]
    refine ⟨_, hw, hm', Or.inl (ext_M' hT hw (fun i hi => m_proper hm' hi) (fun t ht => ?_) ?_ ?_ ?_)⟩
    · rw [e _ (by omega) (by omega), hz t ht]
    · rw [e 2 (by omega) (by omega), e 0 (by omega) (by omega), hc.r1]
    · rw [e 0 (by omega) (by omega)]; rw [ha']; rcases ha with h | h <;> rw [h] <;> decide
    · rw [flip_of ((hδ 1 (by omega)).2 rfl), e 3 (by omega) (by omega), h1, h3]; decide
  simp only [not_forall] at hA
  obtain ⟨q, hqT, hrq, hq1⟩ := hA
  by_cases hB : ∃ t, 1 ≤ t ∧ t < T ∧ ψ (2 * t + 3) = a ∧ ¬ Rg w (2 * t + 3) 0 ∧
      ¬ Rg w (2 * t + 3) 2
  · -- case B: an a-even outside the regions of `h_2` and `r_1`: swap `a, b` on its region
    obtain ⟨t, ht1, ht, hta, hn0, hn2⟩ := hB
    set δ := regOf w (2 * t + 3) with hδ
    have hY : ∀ i ≤ 2 * T + 4, δ i = true → (ψ i).hi = true := fun i hi h => by
      rw [← m_cls hm (by omega) hi (regOf_true.1 h), hta, hahi]
    have keep : ∀ i ≤ 2 * T + 4, (ψ i).hi = false → flip ψ δ i = ψ i := fun i hi h =>
      flip_of_not (Bool.eq_false_iff.2 fun h' => by rw [hY i hi h'] at h; exact absurd h (by decide))
    have k0 : flip ψ δ 0 = ψ 0 := flip_of_not (Bool.eq_false_iff.2 fun h => hn0 (regOf_true.1 h))
    have k2 : flip ψ δ 2 = ψ 2 := flip_of_not (Bool.eq_false_iff.2 fun h => hn2 (regOf_true.1 h))
    have kT : flip ψ δ (2 * T + 3) = ψ (2 * T + 3) :=
      flip_of_not (Bool.eq_false_iff.2 fun h => hn0 ((regOf_true.1 h).trans hR0T.symm))
    have kK : flip ψ δ (2 * T + 4) = ψ (2 * T + 4) :=
      flip_of_not (Bool.eq_false_iff.2 fun h => hn0 ((regOf_true.1 h).trans (m_wrap hm).symm))
    have kz : ∀ t' < T, flip ψ δ (2 * t' + 4) = 0 := fun t' ht' => by
      rw [keep _ (by omega) (by rw [hz t' ht']; rfl), hz t' ht']
    have k1 : flip ψ δ 1 = ψ 1 := keep 1 (by omega) (by rw [h1]; rfl)
    have k3 : flip ψ δ 3 = ψ 3 := keep 3 (by omega) (by rw [h3]; rfl)
    have kt : flip ψ δ (2 * t + 3) = a + c1 := by
      rw [flip_of (regOf_true.2 (Rg.refl w _)), hta]
    have hm' := m_flip hm δ fun p q _ _ h => regOf_resp p q h
    have hw : flip ψ δ (2 * T + 4) = flip ψ δ 0 := by rw [kK, k0, hc.wrap]
    refine ⟨_, hw, hm', Or.inr ⟨⟨hw, fun i hi => m_proper hm' hi, by rw [k2, k0, hc.r1],
      fun t' ht' => by rw [kz t' ht', show (4 : ℕ) = 2 * 0 + 4 from rfl, kz 0 (by omega)], ?_, ?_⟩,
      by rw [show (4 : ℕ) = 2 * 0 + 4 from rfl, kz 0 (by omega)], ⟨by rw [k1, k3, h13],
        Or.inr ⟨t, ht1, ht, by rw [kt, kT, hb]⟩⟩⟩⟩
    · rw [k0, show (4 : ℕ) = 2 * 0 + 4 from rfl, kz 0 (by omega)]
      rw [ha']; rcases ha with h | h <;> rw [h] <;> decide
    · rw [kT, show (4 : ℕ) = 2 * 0 + 4 from rfl, kz 0 (by omega), hb]
      rcases ha with h | h <;> rw [h] <;> decide
  · -- case C
    obtain ⟨ψ', h1', h2', h3'⟩ := caseC hT hc h4 ha ha' h1 h3 hb hs hm ⟨q, hqT, hq1, hrq⟩
      fun t ht1 ht hta => by
        by_contra hcon
        exact hB ⟨t, ht1, ht, hta, fun h => hcon (Or.inl h), fun h => hcon (Or.inr h)⟩
    exact ⟨ψ', h1', h2', Or.inl h3'⟩

/-! ### Assembly: the Kempe co-closure -/

section Assembly

variable {T : ℕ}

theorem compat_add {φ : ℕ → Color} (hφ : Compat T φ) (c : Color) :
    Compat T (fun i => φ i + c) := by
  refine ⟨by simp [hφ.wrap], fun i hi h => hφ.proper i hi (add_right_cancel h), by simp [hφ.r1],
    fun t ht => by simp [hφ.odd t ht], fun h => hφ.h2 (add_right_cancel h),
    fun h => hφ.h1 (add_right_cancel h)⟩

theorem fanTrace_add (φ : ℕ → Color) (c : Color) :
    fanTrace T (fun i => φ i + c) = fanTrace T φ := by
  simp only [fanTrace]
  apply List.map_congr_left
  intro i _
  generalize φ i = x; generalize φ (i + 1) = y; revert x y c; decide

theorem compat_perm {φ : ℕ → Color} (hφ : Compat T φ) (g : EdgePerm) :
    Compat T (fun i => g (φ i)) := by
  refine ⟨by simp [hφ.wrap], fun i hi h => hφ.proper i hi (EdgePerm.apply_injective g h),
    by simp [hφ.r1], fun t ht => by simp [hφ.odd t ht],
    fun h => hφ.h2 (EdgePerm.apply_injective g h), fun h => hφ.h1 (EdgePerm.apply_injective g h)⟩

theorem fanTrace_perm (φ : ℕ → Color) (g : EdgePerm) :
    (fanTrace T φ).map g = fanTrace T (fun i => g (φ i)) := by
  simp [fanTrace, List.map_map, Function.comp_def, EdgePerm.apply_add]

/-- A ring coloring is determined by its trace and its value at position `4`. -/
theorem eq_of_fanTrace {ψ ψ' : ℕ → Color} (h : fanTrace T ψ = fanTrace T ψ') (h4 : ψ 4 = ψ' 4)
    (hT : 1 ≤ T) : ∀ i ≤ 2 * T + 4, ψ i = ψ' i := by
  have hstep : ∀ i < 2 * T + 4, ψ i + ψ' i = ψ (i + 1) + ψ' (i + 1) := by
    intro i hi
    have := congrArg (fun l => l.getD i 0) h
    simp only [fanTrace_getD T _ hi] at this
    generalize ψ i = a at this ⊢; generalize ψ (i + 1) = b at this ⊢
    generalize ψ' i = c at this ⊢; generalize ψ' (i + 1) = d at this ⊢
    revert a b c d; decide
  have hconst : ∀ i ≤ 2 * T + 4, ψ i + ψ' i = ψ 0 + ψ' 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih => rw [← hstep i (by omega), ih (by omega)]
  have h0 : ψ 0 + ψ' 0 = 0 := by rw [← hconst 4 (by omega), h4, add_self]
  intro i hi
  have := hconst i hi
  rw [h0] at this
  exact (add_eq_zero_iff).1 this

open Classical in
/-- The rank of a normalised compatible coloring: level 0 / 1 / 2, and whether the color the
level's swap needs is already `c1`. -/
noncomputable def rkψ (T : ℕ) (ψ : ℕ → Color) : ℕ :=
  if ψ 1 ≠ ψ 3 then 0 else if L1 T ψ then (if ψ 0 = c1 then 2 else 3)
  else (if ψ 3 = c1 then 4 else 5)

open Classical in
noncomputable def rk (T : ℕ) (et : List Color) : ℕ :=
  if h : ∃ ψ, Compat T ψ ∧ ψ 4 = 0 ∧ fanTrace T ψ = et then rkψ T (Classical.choose h) else 0

theorem rkψ_congr {ψ ψ' : ℕ → Color} (h : ∀ i ≤ 2 * T + 4, ψ i = ψ' i) :
    rkψ T ψ = rkψ T ψ' := by
  have hL1 : L1 T ψ ↔ L1 T ψ' := by
    simp only [L1]
    rw [h 1 (by omega), h 3 (by omega), h (2 * T + 3) (by omega)]
    constructor
    · rintro ⟨h1, h2 | ⟨t, ht1, ht2, ht3⟩⟩
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inr ⟨t, ht1, ht2, by rw [← h _ (by omega)]; exact ht3⟩⟩
    · rintro ⟨h1, h2 | ⟨t, ht1, ht2, ht3⟩⟩
      · exact ⟨h1, Or.inl h2⟩
      · exact ⟨h1, Or.inr ⟨t, ht1, ht2, by rw [h _ (by omega)]; exact ht3⟩⟩
  unfold rkψ
  rw [h 0 (by omega), h 1 (by omega), h 3 (by omega)]
  by_cases hl : L1 T ψ
  · rw [if_pos hl, if_pos (hL1.1 hl)]
  · rw [if_neg hl, if_neg (fun h' => hl (hL1.2 h'))]

theorem rkψ_L1 {ψ : ℕ → Color} (h : ψ 1 = ψ 3) (hl : L1 T ψ) :
    rkψ T ψ = if ψ 0 = c1 then 2 else 3 := by
  unfold rkψ; rw [if_neg (not_not.2 h), if_pos hl]

theorem rkψ_L2 {ψ : ℕ → Color} (h : ψ 1 = ψ 3) (hl : ¬ L1 T ψ) :
    rkψ T ψ = if ψ 3 = c1 then 4 else 5 := by
  unfold rkψ; rw [if_neg (not_not.2 h), if_neg hl]

theorem rk_eq (hT : 1 ≤ T) {ψ : ℕ → Color} (hc : Compat T ψ) (h4 : ψ 4 = 0) :
    rk T (fanTrace T ψ) = rkψ T ψ := by
  have hex : ∃ ψ', Compat T ψ' ∧ ψ' 4 = 0 ∧ fanTrace T ψ' = fanTrace T ψ := ⟨ψ, hc, h4, rfl⟩
  rw [rk, dif_pos hex]
  obtain ⟨-, h4', htr⟩ := Classical.choose_spec hex
  exact rkψ_congr (eq_of_fanTrace htr (by rw [h4', h4]) hT)

theorem rkψ_le3 {ψ : ℕ → Color} (h : L1 T ψ) : rkψ T ψ ≤ 3 := by
  unfold rkψ; split_ifs <;> simp_all

theorem ext_of_L0 (hT : 1 ≤ T) {ψ : ℕ → Color} (hc : Compat T ψ) (h4 : ψ 4 = 0)
    (h : ψ 1 ≠ ψ 3) : Ext T ψ :=
  ext_M' hT hc.wrap hc.proper (c_zero hc h4) hc.r1 (by have := hc.h2; rwa [h4] at this) h

/-- **The combinatorial core of the odd n − 2 fan lemma.**  For every `T ≥ 1` (fan hub of odd
degree `n = 2T + 3`), every cc*-compatible ring trace lies in the Kempe co-closure of the
extendable ring traces. -/
theorem fan_core (hT : 1 ≤ T) {φ : ℕ → Color} (hφ : Compat T φ) :
    KempeCoclosure (ExtT T) (fanTrace T φ) := by
  refine kempeCoclosure_of_rank (S := SC T) (rk T) ?_ ⟨φ, hφ, rfl⟩
  rintro et ⟨φ, hφ, rfl⟩ w hm
  -- normalise: hub color `0`
  set ψ : ℕ → Color := fun i => φ i + φ 4 with hψ
  have hc : Compat T ψ := compat_add hφ (φ 4)
  have h4 : ψ 4 = 0 := by simp [hψ]
  have htr : fanTrace T ψ = fanTrace T φ := fanTrace_add φ (φ 4)
  rw [← htr] at hm ⊢
  have hrk := rk_eq hT hc h4
  by_cases hL0 : ψ 1 ≠ ψ 3
  · exact ⟨_, hm, Or.inl ⟨ψ, hc.wrap, rfl, ext_of_L0 hT hc h4 hL0⟩⟩
  have h13 : ψ 1 = ψ 3 := not_not.1 hL0
  have hr3 : ψ 3 ≠ 0 := by have := hc.proper 3 (by omega); rwa [h4] at this
  have hr0 : ψ 0 ≠ 0 := by have := hc.h2; rwa [h4] at this
  by_cases hL1 : L1 T ψ
  · by_cases ha : ψ 0 = c1
    · obtain ⟨ψ', hw, hm', hx⟩ := level1 hT hc h4 ha hL1 hm
      exact ⟨_, hm', Or.inl ⟨ψ', hw, rfl, hx⟩⟩
    · -- orient: send `a` to `c1`
      refine ⟨_, hm, Or.inr ⟨EdgePerm.rotTo (ψ 0), ?_⟩⟩
      rw [fanTrace_perm]
      have hc' := compat_perm hc (EdgePerm.rotTo (ψ 0))
      have h4' : EdgePerm.rotTo (ψ 0) (ψ 4) = 0 := by rw [h4]; simp
      refine ⟨⟨_, hc', rfl⟩, ?_⟩
      rw [rk_eq hT hc' h4', hrk]
      have hL1' : L1 T (fun i => EdgePerm.rotTo (ψ 0) (ψ i)) := by
        obtain ⟨h1, h2 | ⟨t, ht1, ht2, ht3⟩⟩ := hL1
        · exact ⟨by simp [h1], Or.inl (by simp [h2])⟩
        · exact ⟨by simp [h1], Or.inr ⟨t, ht1, ht2, by simp [ht3]⟩⟩
      rw [rkψ_L1 (by simp [h13]) hL1', rkψ_L1 h13 hL1, if_neg ha,
        if_pos (EdgePerm.rotTo_apply_self hr0)]
      omega
  · by_cases hg : ψ 3 = c1
    · obtain ⟨ψ', hw, hm', hx | ⟨hc', h4', hL1'⟩⟩ := level2 hT hc h4 hg h13 hL1 hm
      · exact ⟨_, hm', Or.inl ⟨ψ', hw, rfl, hx⟩⟩
      · refine ⟨_, hm', Or.inr ⟨1, ?_⟩⟩
        rw [fanTrace_perm]
        have e : (fun i => (1 : EdgePerm) (ψ' i)) = ψ' := by funext i; simp
        rw [e]
        refine ⟨⟨_, hc', rfl⟩, ?_⟩
        rw [rk_eq hT hc' h4', hrk]
        have := rkψ_le3 hL1'
        rw [rkψ_L2 h13 hL1, if_pos hg]
        omega
    · refine ⟨_, hm, Or.inr ⟨EdgePerm.rotTo (ψ 3), ?_⟩⟩
      rw [fanTrace_perm]
      have hc' := compat_perm hc (EdgePerm.rotTo (ψ 3))
      have h4' : EdgePerm.rotTo (ψ 3) (ψ 4) = 0 := by rw [h4]; simp
      refine ⟨⟨_, hc', rfl⟩, ?_⟩
      rw [rk_eq hT hc' h4', hrk]
      have hL1' : ¬ L1 T (fun i => EdgePerm.rotTo (ψ 3) (ψ i)) := by
        rintro ⟨h1, h2 | ⟨t, ht1, ht2, ht3⟩⟩
        · exact hL1 ⟨h13, Or.inl (EdgePerm.apply_injective _ h2)⟩
        · exact hL1 ⟨h13, Or.inr ⟨t, ht1, ht2, EdgePerm.apply_injective _ ht3⟩⟩
      rw [rkψ_L2 (by simp [h13]) hL1', rkψ_L2 h13 hL1, if_neg hg,
        if_pos (EdgePerm.rotTo_apply_self hr3)]
      omega

end Assembly

end Fan
end FourColor

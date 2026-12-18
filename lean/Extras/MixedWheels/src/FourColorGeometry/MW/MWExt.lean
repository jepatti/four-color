import FourColorGeometry.MW.MWAdj
import FourColorGeometry.MW.MWDyck
import FourColorGeometry.StromquistPort
import FourColorGeometry.H6.H6Trace

/-! # Mixed wheels: colorings of the wheel from ring colorings (extension lemmas)

Ring colors are given in *positions* `p < R` (the order of `StromquistPort.rl`: position 0 = ring
name 2, 1 = name 1, 2 = name 0, `p ≥ 3` = name `R + 2 - p`).  Wheel face `i ≥ 1` meets positions
`2 + Sp (i-1) … 2 + Sp i` (position `R` means 0); wheel face 0 meets positions 0, 1, 2.

* `cyc2`: a cycle with lists `{colors} \ {B, Y i}` is colorable unless it is odd and all `Y i`
  are equal.
* `proper_of`: a ring coloring plus wheel and hub colors with the obvious local conditions is a
  proper coloring of the edge list `cpE (mwProg mid last)`.
-/

namespace FourColor
namespace MW

open _root_.List Color StromquistPort

/-! ### The 2-list cycle -/

def pick (B y a : Color) : Color :=
  if c1 ≠ B ∧ c1 ≠ y ∧ c1 ≠ a then c1 else
  if c2 ≠ B ∧ c2 ≠ y ∧ c2 ≠ a then c2 else
  if c3 ≠ B ∧ c3 ≠ y ∧ c3 ≠ a then c3 else c0

theorem pick_spec : ∀ B y a : Color, pick B y a ≠ B ∧ pick B y a ≠ y ∧ pick B y a ≠ a := by decide

theorem consec_of_ne {n : ℕ} {Y : ℕ → Color} {i j : ℕ} (hi : i < n) (hj : j < n) (h : Y i ≠ Y j) :
    ∃ k, k + 1 < n ∧ Y k ≠ Y (k + 1) := by
  by_contra hc
  push Not at hc
  have : ∀ m < n, Y m = Y 0 := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => rw [← hc m hm, ih (by omega)]
  exact h (by rw [this i hi, this j hj])

/-- **2-list cycle lemma.** -/
theorem cyc2 (n : ℕ) (hn : 2 ≤ n) (B : Color) (Y : ℕ → Color) (hY : ∀ i < n, Y i ≠ B)
    (hgood : n % 2 = 0 ∨ ∃ i j, i < n ∧ j < n ∧ Y i ≠ Y j) :
    ∃ col : ℕ → Color, (∀ i < n, col i ≠ B ∧ col i ≠ Y i) ∧
      (∀ i, i + 1 < n → col i ≠ col (i + 1)) ∧ col (n - 1) ≠ col 0 := by
  by_cases hc : ∃ k, k + 1 < n ∧ Y k ≠ Y (k + 1)
  · obtain ⟨i0, hi0, hne⟩ := hc
    let idx : ℕ → ℕ := fun j => if i0 + 1 + j < n then i0 + 1 + j else i0 + 1 + j - n
    let D : ℕ → Color := fun j => Nat.rec (Y i0) (fun j d => pick B (Y (idx (j + 1))) d) j
    have D0 : D 0 = Y i0 := rfl
    have DS : ∀ j, D (j + 1) = pick B (Y (idx (j + 1))) (D j) := fun j => rfl
    let jx : ℕ → ℕ := fun i => if i0 + 1 ≤ i then i - (i0 + 1) else i + n - (i0 + 1)
    have hidx : ∀ i < n, jx i ≠ 0 → idx (jx i) = i := by
      intro i hi _
      simp only [idx, jx]; split_ifs <;> omega
    refine ⟨fun i => D (jx i), ?_, ?_, ?_⟩
    · intro i hi
      by_cases h0 : jx i = 0
      · have : i = i0 + 1 := by simp only [jx] at h0; split_ifs at h0 <;> omega
        subst this
        simp only [h0, D0]; exact ⟨hY i0 (by omega), hne⟩
      · obtain ⟨j, hj⟩ : ∃ j, jx i = j + 1 := ⟨jx i - 1, by omega⟩
        have := hidx i hi h0
        simp only [hj, DS]
        rw [hj] at this; rw [this]
        exact ⟨(pick_spec _ _ _).1, (pick_spec _ _ _).2.1⟩
    · intro i hi
      by_cases hii : i = i0
      · subst i
        have h1 : jx (i0 + 1) = 0 := by simp [jx]
        have h2 : jx i0 = (n - 2) + 1 := by simp only [jx]; split_ifs <;> omega
        simp only [h1, h2, DS, D0]
        have := hidx i0 (by omega) (by rw [h2]; omega)
        rw [h2] at this; rw [this]; exact (pick_spec _ _ _).2.1
      · have h2 : jx (i + 1) = jx i + 1 := by simp only [jx]; split_ifs <;> omega
        simp only [h2, DS]; exact Ne.symm (pick_spec _ _ _).2.2
    · have h2 : jx 0 = jx (n - 1) + 1 := by simp only [jx]; split_ifs <;> omega
      simp only [h2, DS]; exact Ne.symm (pick_spec _ _ _).2.2
  · push Not at hc
    have hall : ∀ m < n, Y m = Y 0 := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih => rw [← hc m hm, ih (by omega)]
    have hev : n % 2 = 0 := by
      rcases hgood with h | ⟨i, j, hi, hj, h⟩
      · exact h
      · exact absurd (by rw [hall i hi, hall j hj]) h
    let u := pick B (Y 0) B
    let v := pick B (Y 0) u
    refine ⟨fun i => if i % 2 = 0 then u else v, ?_, ?_, ?_⟩
    · intro i hi
      rw [hall i hi]
      dsimp only
      split_ifs
      · exact ⟨(pick_spec _ _ _).1, (pick_spec _ _ _).2.1⟩
      · exact ⟨(pick_spec _ _ _).1, (pick_spec _ _ _).2.1⟩
    · intro i _
      have huv : u ≠ v := Ne.symm (pick_spec _ _ _).2.2
      dsimp only
      split_ifs <;> first | omega | exact huv | exact Ne.symm huv
    · have huv : u ≠ v := Ne.symm (pick_spec _ _ _).2.2
      simp only [show (n - 1) % 2 = 1 by omega, show 0 % 2 = 0 from rfl]; simp
      exact Ne.symm huv

/-! ### Names and positions -/

def posn (R x : ℕ) : ℕ := if x ≤ 2 then 2 - x else R + 2 - x

/-- name coloring from position colors `f`, wheel colors `col`, hub color `h` -/
def gx (R n : ℕ) (f col : ℕ → Color) (h : Color) (x : ℕ) : Color :=
  if x < R then f (posn R x) else if x < R + n then col (x - R) else h

/-- position colors with `R ↦ 0` -/
def fw (R : ℕ) (f : ℕ → Color) (q : ℕ) : Color := if q = R then f 0 else f q

theorem gx_ring {R n : ℕ} {f col : ℕ → Color} {h : Color} {x : ℕ} (hx : x < R) :
    gx R n f col h x = f (posn R x) := by simp [gx, hx]

theorem rl_gx (R n : ℕ) (f col : ℕ → Color) (h : Color) (hR : 3 ≤ R) :
    rl (gx R n f col h) R = (range R).map f := by
  obtain ⟨m, rfl⟩ : ∃ m, R = m + 3 := ⟨R - 3, by omega⟩
  unfold rl
  rw [show m + 3 - 3 = m by omega]
  have e : range (m + 3) = [0, 1, 2] ++ range' 3 m := by
    rw [range_eq_range', show m + 3 = 3 + m by omega, ← range'_append]; rfl
  rw [e, map_append]
  simp only [gx, posn, map_cons, map_nil, cons_append, nil_append]
  simp only [show (2 : ℕ) < m + 3 by omega, show (1 : ℕ) < m + 3 by omega,
    show (0 : ℕ) < m + 3 by omega, if_true, show (2 : ℕ) ≤ 2 by omega, show (1 : ℕ) ≤ 2 by omega,
    show (0 : ℕ) ≤ 2 by omega]
  congr 3
  apply ext_getElem (by simp)
  intro i h1 h2
  simp only [length_reverse, length_map, length_range'] at h1
  rw [getElem_reverse, getElem_map, getElem_map, getElem_range', getElem_range']
  simp only [length_map, length_range']
  rw [gx_ring (by omega)]
  simp only [posn, if_neg (show ¬ (3 + 1 * (m - 1 - i) ≤ 2) by omega)]
  congr 1; omega

theorem gx_w {R n : ℕ} {f col : ℕ → Color} {h : Color} {i : ℕ} (hi : i < n) :
    gx R n f col h (R + i) = col i := by
  simp [gx, show ¬ R + i < R by omega, show R + i < R + n by omega]

theorem gx_hub {R n : ℕ} {f col : ℕ → Color} {h : Color} :
    gx R n f col h (R + n) = h := by
  simp [gx]

theorem trace_pos (R : ℕ) (f : ℕ → Color) (hR : 1 ≤ R) :
    trace ((range R).map f) = (range R).map fun i => fw R f i + fw R f (i + 1) := by
  rw [show (range R).map f = (range R).map (fw R f) from
    map_congr_left (fun q hq => by simp [fw, show q ≠ R by simp at hq; omega])]
  exact H6T.trace_range (fw R f) R hR (by simp [fw])

theorem add_eq_zero_iff' : ∀ x y : Color, x + y = 0 ↔ x = y := by decide

theorem zero_notin_trace (R : ℕ) (f : ℕ → Color) (hR : 1 ≤ R)
    (hring : ∀ p, p + 1 < R → f p ≠ f (p + 1)) (hwrap : f (R - 1) ≠ f 0) :
    (0 : Color) ∉ trace ((range R).map f) := by
  rw [trace_pos R f hR]
  simp only [mem_map, mem_range, not_exists, not_and]
  intro i hi heq
  have := (add_eq_zero_iff' _ _).mp heq
  by_cases h : i + 1 < R
  · simp only [fw, show i ≠ R by omega, show i + 1 ≠ R by omega, if_false] at this
    exact hring i h this
  · simp only [fw, show i ≠ R by omega, show i + 1 = R by omega, if_true, if_false] at this
    rw [show i = R - 1 by omega] at this; exact hwrap this

/-! ### Proper colorings of the wheel graph -/

variable {mid : List Bool} {last : Bool}

theorem Sp_le_R (hm : mid ≠ []) {i : ℕ} (hi : i < mid.length + 2) :
    Sp mid last i ≤ rq mid last - 1 := by
  rw [← Sp_full]; exact Sp_mono (by omega)

theorem proper_of (hm : mid ≠ []) {f col : ℕ → Color} {h : Color}
    (hring : ∀ p, p + 1 < rq mid last + 1 → f p ≠ f (p + 1)) (hwrap : f (rq mid last) ≠ f 0)
    (hw0 : col 0 ≠ f 0 ∧ col 0 ≠ f 1 ∧ col 0 ≠ f 2)
    (hwi : ∀ i, 1 ≤ i → i < mid.length + 2 → ∀ q, 2 + Sp mid last (i - 1) ≤ q →
      q ≤ 2 + Sp mid last i → col i ≠ fw (rq mid last + 1) f q)
    (hww : ∀ i, i + 1 < mid.length + 2 → col i ≠ col (i + 1))
    (hwr : col (mid.length + 1) ≠ col 0)
    (hhub : ∀ i < mid.length + 2, h ≠ col i) :
    Proper (cpE (mwProg mid last)) (gx (rq mid last + 1) (mid.length + 2) f col h) := by
  set R := rq mid last + 1 with hR
  set n := mid.length + 2 with hn
  have hRge : mid.length + 3 ≤ R := by have := rq_ge mid last; omega
  have hl1 := length_pos_of_ne_nil hm
  have key : ∀ x y, StrE mid last R n x y → gx R n f col h x ≠ gx R n f col h y := by
    intro x y hs
    rcases hs with ⟨hx, hy, hxy⟩ | ⟨i, hi, rfl, hwa⟩ | ⟨i, hi, hxy⟩ | ⟨-, hxy⟩ | ⟨i, hi, hxy⟩
    · rw [gx_ring hx, gx_ring hy]
      rcases hxy with rfl | ⟨rfl, rfl⟩
      · by_cases hy2 : y ≤ 1
        · have := hring (1 - y) (by omega)
          simp only [posn, show y + 1 ≤ 2 by omega, show y ≤ 2 by omega, if_true]
          rw [show 2 - (y + 1) = 1 - y by omega, show 2 - y = 1 - y + 1 by omega]; exact this
        · by_cases hy3 : y = 2
          · subst hy3
            simp only [posn, show ¬ (2 + 1 ≤ 2) by omega, if_false, show (2 : ℕ) ≤ 2 by omega, if_true]
            rw [show R + 2 - (2 + 1) = rq mid last by omega]; exact hwrap
          · simp only [posn, show ¬ (y + 1 ≤ 2) by omega, show ¬ (y ≤ 2) by omega, if_false]
            have := hring (R + 2 - (y + 1)) (by omega)
            rwa [show R + 2 - (y + 1) + 1 = R + 2 - y by omega] at this
      · simp only [posn, show (0 : ℕ) ≤ 2 by omega, show ¬ (R - 1 ≤ 2) by omega, if_true, if_false]
        have := hring 2 (by omega)
        rwa [show R + 2 - (R - 1) = 2 + 1 by omega]
    · obtain ⟨hx, hcase⟩ := hwa
      rw [gx_ring hx, gx_w hi]
      rcases hcase with ⟨rfl, hx2⟩ | ⟨hi1, hlo, hhi⟩
      · rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl
        · exact Ne.symm hw0.2.2
        · exact Ne.symm hw0.2.1
        · exact Ne.symm hw0.1
      · have hSi := Sp_le_R (last := last) hm hi
        have hSm := Sp_mono (mid := mid) (last := last) (show i - 1 ≤ i by omega)
        simp only [xe] at hlo hhi
        by_cases hx0 : x = 0
        · subst hx0
          simp only [if_true] at hlo hhi
          have := hwi i hi1 hi 2 (by omega) (by omega)
          simp only [fw, show (2 : ℕ) ≠ R by omega, if_false] at this
          simpa [posn] using Ne.symm this
        · simp only [hx0, if_false] at hlo hhi
          have hx1 : x ≠ 1 := by intro h1; omega
          by_cases hx2 : x = 2
          · subst hx2
            have := hwi i hi1 hi R (by omega) (by omega)
            simp only [fw, if_true] at this
            simpa [posn] using Ne.symm this
          · have := hwi i hi1 hi (R + 2 - x) (by omega) (by omega)
            simp only [fw, show R + 2 - x ≠ R by omega, if_false] at this
            simp only [posn, show ¬ (x ≤ 2) by omega, if_false]
            exact Ne.symm this
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [show R + i + 1 = R + (i + 1) by omega, gx_w (by omega), gx_w (by omega)]
        exact Ne.symm (hww i hi)
      · rw [show R + i + 1 = R + (i + 1) by omega, gx_w (by omega), gx_w (by omega)]
        exact hww i hi
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [show R + n - 1 = R + (mid.length + 1) by omega, gx_w (by omega),
          show R = R + 0 by omega, gx_w (by omega)]
        exact hwr
      · rw [show R + n - 1 = R + (mid.length + 1) by omega, gx_w (by omega),
          show R = R + 0 by omega, gx_w (by omega)]
        exact Ne.symm hwr
    · rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [gx_hub, gx_w hi]; exact hhub i hi
      · rw [gx_hub, gx_w hi]; exact Ne.symm (hhub i hi)
  intro e he
  unfold cpE at he
  rw [cprsize_mw, cpksize_mw, adjE_mw mid last hm] at he
  rcases mwE_sound hm e he with hs | hs
  · exact key _ _ hs
  · exact Ne.symm (key _ _ hs)

end MW
end FourColor

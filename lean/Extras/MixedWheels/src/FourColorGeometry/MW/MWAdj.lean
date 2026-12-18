import FourColorGeometry.MW.MWProg

/-! # Mixed wheels: what the edges are (soundness of `mwE`)

Faces after `w_0` have kinds `L = mid ++ [last]`; `Sp i` = ring faces peeled by faces `1..i`.
Ring names `x < R`, extended `xe` (`0 ↦ R`).  Wheel `i ≥ 1` meets the ring names in
`[R - Sp i, R - Sp (i-1)]` (extended), wheel `0` meets `0, 1, 2`. -/

namespace FourColor
namespace MW

open _root_.List

variable (mid : List Bool) (last : Bool)

/-- ring faces peeled by wheel faces `1 … i` -/
def Sp (i : ℕ) : ℕ := (((mid ++ [last]).take i).map pk).sum

def xe (R x : ℕ) : ℕ := if x = 0 then R else x

/-- ring name `x` is a neighbor of wheel face `i` -/
def WAdj (R i x : ℕ) : Prop :=
  x < R ∧ ((i = 0 ∧ x ≤ 2) ∨ (1 ≤ i ∧ R - Sp mid last i ≤ xe R x ∧ xe R x ≤ R - Sp mid last (i - 1)))

/-- the structural edges (one orientation) -/
def StrE (R n x y : ℕ) : Prop :=
  (x < R ∧ y < R ∧ (x = y + 1 ∨ (x = 0 ∧ y = R - 1))) ∨
  (∃ i < n, y = R + i ∧ WAdj mid last R i x) ∨
  (∃ i, i + 1 < n ∧ ((x = R + i + 1 ∧ y = R + i) ∨ (x = R + i ∧ y = R + i + 1))) ∨
  (n ≥ 1 ∧ ((x = R + n - 1 ∧ y = R) ∨ (x = R ∧ y = R + n - 1))) ∨
  (∃ i < n, (x = R + n ∧ y = R + i) ∨ (x = R + i ∧ y = R + n))

def Str (R n x y : ℕ) : Prop := StrE mid last R n x y ∨ StrE mid last R n y x

variable {mid last}

theorem Sp_zero : Sp mid last 0 = 0 := by simp [Sp]

theorem Sp_succ (i : ℕ) (hi : i < mid.length + 1) :
    Sp mid last (i + 1) = Sp mid last i + pk ((mid ++ [last]).getD i true) := by
  simp only [Sp]
  rw [take_succ, map_append, sum_append, getElem?_eq_getElem (by simp; omega)]
  simp [getD_eq_getElem?_getD, getElem?_eq_getElem (show i < (mid ++ [last]).length by simp; omega)]

theorem Sp_full : Sp mid last (mid.length + 1) = rq mid last - 1 := by
  simp only [Sp, rq]
  rw [take_of_length_le (by simp)]
  simp; omega

theorem Sp_mono {i j : ℕ} (h : i ≤ j) : Sp mid last i ≤ Sp mid last j := by
  simp only [Sp]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [take_add, map_append, sum_append]; omega

theorem Sp_le_two (i : ℕ) : Sp mid last (i + 1) ≤ Sp mid last i + 2 := by
  by_cases hi : i < mid.length + 1
  · rw [Sp_succ i hi]; have : pk ((mid ++ [last]).getD i true) ≤ 2 := by
      unfold pk; split <;> omega
    omega
  · simp only [Sp]
    rw [take_of_length_le (by simp; omega), take_of_length_le (by simp; omega)]; omega

theorem Sp_lt (i : ℕ) (hi : i < mid.length + 1) : Sp mid last i < Sp mid last (i + 1) := by
  rw [Sp_succ i hi]; have := pk_pos ((mid ++ [last]).getD i true); omega

theorem getD_mid {i : ℕ} {b : Bool} {m : List Bool} (h : mid.drop i = b :: m) :
    (mid ++ [last]).getD i true = b ∧ i < mid.length := by
  have hi : i < mid.length := by
    by_contra hc; rw [drop_of_length_le (by omega)] at h; simp at h
  refine ⟨?_, hi⟩
  rw [getD_eq_getElem?_getD, getElem?_append_left hi]
  have := congrArg (·[0]?) h
  simp only [getElem?_drop, add_zero, getElem?_cons_zero] at this
  rw [this]; rfl

theorem drop_tail {i : ℕ} {b : Bool} {m : List Bool} (h : mid.drop i = b :: m) : mid.drop (i + 1) = m := by
  rw [← drop_drop, h]; rfl

/-! ### Helpers -/

theorem str_ring {R n x y : ℕ} (hx : x < R) (hy : y < R) (h : x = y + 1) : Str mid last R n x y :=
  Or.inl (Or.inl ⟨hx, hy, Or.inl h⟩)

theorem str_w {R n x i : ℕ} (hi : i < n) (hw : WAdj mid last R i x) : Str mid last R n x (R + i) :=
  Or.inl (Or.inr (Or.inl ⟨i, hi, rfl, hw⟩))

theorem str_ww {R n i : ℕ} (hi : i + 1 < n) : Str mid last R n (R + i + 1) (R + i) :=
  Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)))

theorem str_hub {R n i : ℕ} (hi : i < n) : Str mid last R n (R + i) (R + n) :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩))))

theorem str_symm {R n x y : ℕ} (h : Str mid last R n x y) : Str mid last R n y x := Or.symm h

theorem wadj_mid {R i x : ℕ} (hx0 : x ≠ 0) (hxR : x < R) (hi : 1 ≤ i)
    (h1 : R - Sp mid last i ≤ x) (h2 : x ≤ R - Sp mid last (i - 1)) : WAdj mid last R i x := by
  refine ⟨hxR, Or.inr ⟨hi, ?_, ?_⟩⟩ <;> simp [xe, hx0] <;> omega

/-! ### Soundness of the edge list -/

theorem eMid_sound (R : ℕ) (hR : R = rq mid last + 1) : ∀ (m : List Bool) (k q : ℕ), mid.drop k = m →
    q = R - 1 - Sp mid last k → ∀ e ∈ eMid R q (k + 1) m, Str mid last R (mid.length + 2) e.1 e.2
  | [], _, _, _, _ => by simp [eMid]
  | b :: m, k, q, hd, hq => by
    obtain ⟨hb, hk⟩ := getD_mid (last := last) hd
    have hs := Sp_succ (mid := mid) (last := last) k (by omega)
    rw [hb] at hs
    have hfull := Sp_full (mid := mid) (last := last)
    have hmono := Sp_mono (mid := mid) (last := last) (show k + 1 ≤ mid.length + 1 by omega)
    have hm1 := Sp_mono (mid := mid) (last := last) (show k + 2 ≤ mid.length + 1 by omega)
    have hlt : Sp mid last (k + 1) < Sp mid last (k + 2) := Sp_lt (k + 1) (by omega)
    have rqg := rq_ge mid last
    have ih := eMid_sound R hR m (k + 1) (q - pk b) (drop_tail hd) (by omega)
    intro e he
    cases b with
    | true =>
      simp only [pk, if_true] at hs ih
      simp only [eMid, mem_append, mem_cons, not_mem_nil, or_false] at he
      rcases he with (rfl | rfl | rfl | rfl | rfl) | he
      · exact str_ring (by omega) (by omega) (by omega)
      · exact str_w (i := k + 1) (by omega) (wadj_mid (by omega) (by omega) (by omega) (by omega)
          (by rw [show k + 1 - 1 = k by omega]; omega))
      · exact str_ring (by omega) (by omega) (by omega)
      · exact str_w (i := k + 2) (by omega) (wadj_mid (by omega) (by omega) (by omega) (by omega)
          (by rw [show k + 2 - 1 = k + 1 by omega]; omega))
      · exact str_w (i := k + 1) (by omega) (wadj_mid (by omega) (by omega) (by omega) (by omega)
          (by rw [show k + 1 - 1 = k by omega]; omega))
      · exact ih e (by simpa [show k + 1 + 1 = k + 2 by omega] using he)
    | false =>
      simp only [pk, Bool.false_eq_true, if_false] at hs ih
      simp only [eMid, mem_append, mem_cons, not_mem_nil, or_false] at he
      rcases he with (rfl | rfl | rfl) | he
      · exact str_ring (by omega) (by omega) (by omega)
      · exact str_w (i := k + 2) (by omega) (wadj_mid (by omega) (by omega) (by omega) (by omega)
          (by rw [show k + 2 - 1 = k + 1 by omega]; omega))
      · exact str_w (i := k + 1) (by omega) (wadj_mid (by omega) (by omega) (by omega) (by omega)
          (by rw [show k + 1 - 1 = k by omega]; omega))
      · exact ih e (by simpa [show k + 1 + 1 = k + 2 by omega] using he)

theorem ych_sound (R n : ℕ) : ∀ j, j + 1 < n → ∀ e ∈ ych (R + n) R j, Str mid last R n e.1 e.2
  | 0, _ => by
    intro e he; simp only [ych, mem_cons, not_mem_nil, or_false] at he; subst he
    exact str_symm (by simpa using str_hub (mid := mid) (last := last) (R := R) (n := n) (i := 0) (by omega))
  | j + 1, hj => by
    intro e he
    simp only [ych, mem_cons] at he
    rcases he with rfl | rfl | he
    · exact str_hub (i := j + 1) (by omega)
    · exact str_ww (i := j) (by omega)
    · exact ych_sound R n j (by omega) e he

/-- **Every edge of the mixed wheel's edge list is a structural edge.** -/
theorem mwE_sound (hm : mid ≠ []) : ∀ e ∈ mwE mid last,
    Str mid last (rq mid last + 1) (mid.length + 2) e.1 e.2 := by
  set R := rq mid last + 1 with hR
  have hl1 := length_pos_of_ne_nil hm
  have rqg := rq_ge mid last
  have hfull := Sp_full (mid := mid) (last := last)
  have hs := Sp_succ (mid := mid) (last := last) mid.length (by omega)
  have hlastD : (mid ++ [last]).getD mid.length true = last := by simp
  rw [hlastD] at hs
  have hS0 : Sp mid last 0 = 0 := Sp_zero
  have hS1 := Sp_lt (mid := mid) (last := last) 0 (by omega)
  have hS1' := Sp_mono (mid := mid) (last := last) (show 1 ≤ mid.length + 1 by omega)
  intro e he
  simp only [mwE, ← hR, mem_append, mem_cons, not_mem_nil, or_false] at he
  rcases he with (((rfl | rfl | rfl | rfl | rfl | rfl) | he) | he) | he
  · exact str_ring (by omega) (by omega) rfl
  · exact str_w (i := 0) (by omega) ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩
  · exact str_symm (str_ring (by omega) (by omega) rfl)
  · exact Or.inl (Or.inl ⟨by omega, by omega, Or.inr ⟨rfl, rfl⟩⟩)
  · exact str_w (i := 1) (by omega) ⟨by omega, Or.inr ⟨le_rfl, by simp [xe], by simp [xe, hS0]⟩⟩
  · exact str_w (i := 0) (by omega) ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩
  · exact eMid_sound R hR mid 0 (R - 1) rfl (by rw [hS0]; rfl) e he
  · cases last with
    | true =>
      simp only [pk, if_true] at hs
      simp only [eLast, mem_cons, not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl
      · exact str_ring (by omega) (by omega) rfl
      · exact str_w (i := mid.length + 1) (by omega) (wadj_mid (by omega) (by omega) (by omega)
          (by omega) (by rw [show mid.length + 1 - 1 = mid.length by omega]; omega))
      · exact str_w (i := 0) (by omega) ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩
      · exact str_w (i := mid.length + 1) (by omega) (wadj_mid (by omega) (by omega) (by omega)
          (by omega) (by rw [show mid.length + 1 - 1 = mid.length by omega]; omega))
    | false =>
      simp only [pk, Bool.false_eq_true, if_false] at hs
      simp only [eLast, mem_cons, not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact str_w (i := 0) (by omega) ⟨by omega, Or.inl ⟨rfl, by omega⟩⟩
      · exact str_w (i := mid.length + 1) (by omega) (wadj_mid (by omega) (by omega) (by omega)
          (by omega) (by rw [show mid.length + 1 - 1 = mid.length by omega]; omega))
  · simp only [eHub, mem_append, mem_cons, not_mem_nil, or_false] at he
    rcases he with (rfl | rfl | rfl) | he
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, Or.inl ⟨by omega, rfl⟩⟩))))
    · have := str_hub (mid := mid) (last := last) (R := R) (n := mid.length + 2) (i := mid.length + 1) (by omega)
      rw [show R + (mid.length + 1) = R + mid.length + 1 by omega,
        show R + (mid.length + 2) = R + mid.length + 2 by omega] at this
      exact this
    · rw [if_neg (by omega)]
      exact str_ww (i := mid.length) (by omega)
    · have := ych_sound (mid := mid) (last := last) R (mid.length + 2) mid.length (by omega) e
      rw [show R + (mid.length + 2) = R + mid.length + 2 by omega] at this
      exact this he

end MW
end FourColor

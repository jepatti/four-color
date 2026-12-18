import FourColorGeometry.MW.MWExt

/-! # Mixed wheels: which ring traces extend, and the one Kempe change

Ring colorings with every even position `B` and every odd position `≠ B` (what the spider contract
forces).  `nt_of_good`: they extend to the wheel unless the hub degree is odd and all odd positions
have one color.  `kc_wheel`: in that last case one Kempe change (`kc_rep`) fixes it, when the last
wheel face is a pentagon. -/

namespace FourColor
namespace MW

open _root_.List Color StromquistPort

variable {mid : List Bool} {last : Bool}

/-- block-word condition: ring even, and every hexagon after `w_0` starts at an even offset -/
def BW (mid : List Bool) (last : Bool) : Prop :=
  (rq mid last + 1) % 2 = 0 ∧ ∀ i, 1 ≤ i → i < mid.length + 2 →
    Sp mid last i = Sp mid last (i - 1) + 2 → Sp mid last (i - 1) % 2 = 0

/-- the odd position seen by wheel face `i` -/
def oddIn (mid : List Bool) (last : Bool) (i : ℕ) : ℕ :=
  if i = 0 then 1 else if Sp mid last (i - 1) % 2 = 1 then 2 + Sp mid last (i - 1)
  else 3 + Sp mid last (i - 1)

theorem find_step (S : ℕ → ℕ) (v : ℕ) : ∀ N, S 0 < v → v ≤ S N →
    ∃ i, 1 ≤ i ∧ i ≤ N ∧ S (i - 1) < v ∧ v ≤ S i
  | 0, h1, h2 => absurd h2 (by omega)
  | N + 1, h1, h2 => by
    by_cases h : v ≤ S N
    · obtain ⟨i, a, b, c, d⟩ := find_step S v N h1 h
      exact ⟨i, a, by omega, c, d⟩
    · exact ⟨N + 1, by omega, le_refl _, by simpa using (show S N < v by omega), h2⟩

section
variable (hm : mid ≠ []) (hbw : BW mid last)
include hm hbw

theorem Sp_steps {i : ℕ} (h1 : 1 ≤ i) (hi : i < mid.length + 2) :
    Sp mid last (i - 1) < Sp mid last i ∧ Sp mid last i ≤ Sp mid last (i - 1) + 2 ∧
    Sp mid last i ≤ rq mid last - 1 := by
  refine ⟨?_, ?_, Sp_le_R hm hi⟩
  · have := Sp_lt (mid := mid) (last := last) (i - 1) (by omega)
    rwa [show i - 1 + 1 = i by omega] at this
  · have := Sp_le_two (mid := mid) (last := last) (i - 1)
    rwa [show i - 1 + 1 = i by omega] at this

theorem oddIn_spec {i : ℕ} (hi : i < mid.length + 2) :
    oddIn mid last i < rq mid last + 1 ∧ oddIn mid last i % 2 = 1 := by
  have hR := rq_ge mid last
  have hl1 := length_pos_of_ne_nil hm
  unfold oddIn
  by_cases h0 : i = 0
  · simp [h0]; omega
  · have := Sp_steps hm hbw (i := i) (by omega) hi
    have hev := hbw.1
    simp only [h0, if_false]
    split_ifs with h <;> omega

theorem oddIn_uniq {i q : ℕ} (h1 : 1 ≤ i) (hi : i < mid.length + 2)
    (hlo : 2 + Sp mid last (i - 1) ≤ q) (hhi : q ≤ 2 + Sp mid last i) (hq : q % 2 = 1) :
    q = oddIn mid last i := by
  have := Sp_steps hm hbw h1 hi
  have hb := hbw.2 i h1 hi
  unfold oddIn
  simp only [show i ≠ 0 by omega, if_false]
  split_ifs with h
  · by_contra hne
    have : Sp mid last i = Sp mid last (i - 1) + 2 := by omega
    have := hb this; omega
  · omega

theorem oddIn_cover {p : ℕ} (hp : p < rq mid last + 1) (hp1 : p % 2 = 1) :
    ∃ i < mid.length + 2, oddIn mid last i = p := by
  by_cases h1 : p = 1
  · exact ⟨0, by omega, by simp [oddIn, h1]⟩
  · have hfull := Sp_full (mid := mid) (last := last)
    obtain ⟨i, a, b, c, d⟩ := find_step (fun i => 2 + Sp mid last i) p (mid.length + 1)
      (by show 2 + Sp mid last 0 < p; rw [Sp_zero]; omega)
      (by show p ≤ 2 + Sp mid last (mid.length + 1); omega)
    refine ⟨i, by omega, ?_⟩
    exact (oddIn_uniq hm hbw a (by omega) (by have c' : 2 + Sp mid last (i - 1) < p := c; omega) d hp1).symm

/-- **Extension of good ring colorings** (as a proper coloring of the edge list). -/
theorem ext_good {f : ℕ → Color} {B : Color}
    (hev : ∀ p < rq mid last + 1, p % 2 = 0 → f p = B)
    (hod : ∀ p < rq mid last + 1, p % 2 = 1 → f p ≠ B)
    (hgood : (mid.length + 2) % 2 = 0 ∨ ∃ p q, p < rq mid last + 1 ∧ q < rq mid last + 1 ∧
      p % 2 = 1 ∧ q % 2 = 1 ∧ f p ≠ f q) :
    ∃ col : ℕ → Color, Proper (cpE (mwProg mid last)) (gx (rq mid last + 1) (mid.length + 2) f col B) ∧
      (∀ p, p + 1 < rq mid last + 1 → f p ≠ f (p + 1)) ∧ f (rq mid last) ≠ f 0 := by
  have hR := rq_ge mid last
  have hl1 := length_pos_of_ne_nil hm
  have hRev := hbw.1
  set R := rq mid last + 1 with hRdef
  set n := mid.length + 2 with hn
  let Y : ℕ → Color := fun i => f (oddIn mid last i)
  have hY : ∀ i < n, Y i ≠ B := fun i hi =>
    hod _ (oddIn_spec hm hbw hi).1 (oddIn_spec hm hbw hi).2
  have hg' : n % 2 = 0 ∨ ∃ i j, i < n ∧ j < n ∧ Y i ≠ Y j := by
    rcases hgood with h | ⟨p, q, hp, hq, hp1, hq1, hne⟩
    · exact Or.inl h
    · obtain ⟨i, hi, rfl⟩ := oddIn_cover hm hbw hp hp1
      obtain ⟨j, hj, rfl⟩ := oddIn_cover hm hbw hq hq1
      exact Or.inr ⟨i, j, hi, hj, hne⟩
  obtain ⟨col, hcol, hadj, hwr⟩ := cyc2 n (by omega) B Y hY hg'
  have hring : ∀ p, p + 1 < R → f p ≠ f (p + 1) := by
    intro p hp
    rcases Nat.mod_two_eq_zero_or_one p with h | h
    · rw [hev p (by omega) h]; exact Ne.symm (hod _ hp (by omega))
    · rw [hev (p + 1) hp (by omega)]; exact hod p (by omega) h
  have hwrap : f (rq mid last) ≠ f 0 := by
    rw [hev 0 (by omega) rfl]; exact hod _ (by omega) (by omega)
  have hprop := proper_of (last := last) hm (f := f) (col := col) (h := B) hring hwrap
    ⟨by rw [hev 0 (by omega) rfl]; exact (hcol 0 (by omega)).1,
     by have := (hcol 0 (by omega)).2; simpa [Y, oddIn] using this,
     by rw [hev 2 (by omega) rfl]; exact (hcol 0 (by omega)).1⟩
    (by
      intro i h1 hi q hlo hhi
      have := Sp_steps hm hbw h1 hi
      by_cases hqR : q = R
      · simp only [fw]; rw [if_pos (by omega), hev 0 (by omega) rfl]; exact (hcol i hi).1
      · simp only [fw]; rw [if_neg (by omega)]
        rcases Nat.mod_two_eq_zero_or_one q with h | h
        · rw [hev q (by omega) h]; exact (hcol i hi).1
        · rw [oddIn_uniq hm hbw h1 hi hlo hhi h]; exact (hcol i hi).2)
    hadj (by rw [show mid.length + 1 = n - 1 by omega]; exact hwr)
    (fun i hi => Ne.symm (hcol i hi).1)
  exact ⟨col, hprop, hring, hwrap⟩

theorem nt_of_good {f : ℕ → Color} {B : Color}
    (hev : ∀ p < rq mid last + 1, p % 2 = 0 → f p = B)
    (hod : ∀ p < rq mid last + 1, p % 2 = 1 → f p ≠ B)
    (hgood : (mid.length + 2) % 2 = 0 ∨ ∃ p q, p < rq mid last + 1 ∧ q < rq mid last + 1 ∧
      p % 2 = 1 ∧ q % 2 = 1 ∧ f p ≠ f q) :
    NT (mwProg mid last) (trace ((range (rq mid last + 1)).map f)) := by
  have hR := rq_ge mid last
  obtain ⟨col, hprop, hring, hwrap⟩ := ext_good hm hbw hev hod hgood
  refine ⟨_, hprop, ?_, ?_⟩
  · rw [cprsize_mw, rl_gx _ _ _ _ _ (by omega)]
    exact zero_notin_trace _ f (by omega) hring
      (by rw [show rq mid last + 1 - 1 = rq mid last by omega]; exact hwrap)
  · rw [cprsize_mw, rl_gx _ _ _ _ _ (by omega)]

end

/-! ### Trace computations -/

theorem tr_eq (R : ℕ) (hR : 1 ≤ R) (f τ : ℕ → Color)
    (h : ∀ i < R, fw R f i + fw R f (i + 1) = τ i) :
    trace ((range R).map f) = (range R).map τ := by
  rw [trace_pos R f hR]
  exact map_congr_left (fun i hi => h i (by simpa using hi))

theorem map_const_on (s b : ℕ) (φ : ℕ → Color) (x : Color)
    (h : ∀ j, s ≤ j → j < s + b → φ j = x) : (range' s b).map φ = replicate b x := by
  apply eq_replicate_iff.mpr
  refine ⟨by simp, ?_⟩
  intro y hy
  simp only [mem_map, mem_range'_1] at hy
  obtain ⟨j, ⟨h1, h2⟩, rfl⟩ := hy
  exact h j h1 h2

theorem listA (a l m : ℕ) :
    replicate a c2 ++ c3 :: replicate l c3 ++ c3 :: replicate m c2 =
      (range (a + (l + 2) + m)).map (fun j => if a ≤ j ∧ j ≤ a + l + 1 then c3 else c2) := by
  rw [range_eq_range', ← range'_append_1, ← range'_append_1, map_append, map_append]
  rw [map_const_on 0 a _ c2 (fun j h1 h2 => by rw [if_neg (by omega)]),
    map_const_on (0 + a) (l + 2) _ c3 (fun j h1 h2 => by rw [if_pos (by omega)]),
    map_const_on (0 + (a + (l + 2))) m _ c2 (fun j h1 h2 => by rw [if_neg (by omega)])]
  simp [replicate_succ, append_assoc]
  induction l with
  | zero => rfl
  | succ l ih => simp [replicate_succ, ih]

theorem listB (R : ℕ) (hR : 2 ≤ R) :
    c3 :: replicate (R - 2) c2 ++ [c3] =
      (range R).map (fun j => if j = 0 ∨ j = R - 1 then c3 else c2) := by
  obtain ⟨m, rfl⟩ : ∃ m, R = m + 2 := ⟨R - 2, by omega⟩
  rw [range_eq_range', show m + 2 = 1 + m + 1 by omega, ← range'_append_1, ← range'_append_1,
    map_append, map_append]
  rw [map_const_on (0 + 1) m _ c2 (fun j h1 h2 => by rw [if_neg (by omega)])]
  simp

/-! ### The ring colorings used by the Kempe step -/

/-- case A: odd positions `a+1 … a+l+1` get `c3`, other odd ones `c2`, even ones `c0` -/
def fA (a l p : ℕ) : Color := if p % 2 = 0 then c0 else if a + 1 ≤ p ∧ p ≤ a + l + 1 then c3 else c2

/-- case B: position 0 gets `c1`, other even ones `c0`, odd ones `c2` -/
def fB (p : ℕ) : Color := if p = 0 then c1 else if p % 2 = 0 then c0 else c2

theorem trace_fA {R a l : ℕ} (hR : 2 ≤ R) (hRe : R % 2 = 0) (ha : a % 2 = 0) (hl : l % 2 = 0)
    (hal : a + l + 2 ≤ R) :
    trace ((range R).map (fA a l)) =
      replicate a c2 ++ c3 :: replicate l c3 ++ c3 :: replicate (R - a - l - 2) c2 := by
  rw [listA, show a + (l + 2) + (R - a - l - 2) = R by omega]
  apply tr_eq R (by omega)
  intro i hi
  simp only [fw, fA]
  split_ifs <;> first | decide | omega | contradiction

theorem trace_fB {R : ℕ} (hR : 2 ≤ R) (hRe : R % 2 = 0) :
    trace ((range R).map fB) = c3 :: replicate (R - 2) c2 ++ [c3] := by
  rw [listB R hR]
  apply tr_eq R (by omega)
  intro i hi
  simp only [fw, fB]
  split_ifs <;> first | decide | omega | contradiction

section
variable (hm : mid ≠ []) (hbw : BW mid last)
include hm hbw

theorem nt_A {a l : ℕ} (ha : a % 2 = 0) (hl : l % 2 = 0) (hal : a + l + 2 ≤ rq mid last + 1)
    (hne : a ≠ 0 ∨ a + l + 2 ≠ rq mid last + 1) :
    NT (mwProg mid last) (trace ((range (rq mid last + 1)).map (fA a l))) := by
  have hR := rq_ge mid last
  have hl1 := length_pos_of_ne_nil hm
  have hRe := hbw.1
  refine nt_of_good hm hbw (B := c0) (fun p _ hp => by simp [fA, hp])
    (fun p _ hp => by simp only [fA]; split_ifs <;> first | decide | omega) (Or.inr ?_)
  by_cases ha0 : a = 0
  · have h : a + l + 2 ≠ rq mid last + 1 := by omega
    exact ⟨1, a + l + 3, by omega, by omega, rfl, by omega, by
      simp only [fA]; split_ifs <;> first | decide | omega⟩
  · exact ⟨1, a + 1, by omega, by omega, rfl, by omega, by
      simp only [fA]; split_ifs <;> first | decide | omega⟩

theorem ext_B (hlast : last = false) (hodd : (mid.length + 2) % 2 = 1) :
    ∃ col : ℕ → Color, Proper (cpE (mwProg mid last)) (gx (rq mid last + 1) (mid.length + 2) fB col c2) ∧
      (∀ p, p + 1 < rq mid last + 1 → fB p ≠ fB (p + 1)) ∧ fB (rq mid last) ≠ fB 0 := by
  have hR := rq_ge mid last
  have hl1 := length_pos_of_ne_nil hm
  have hRe := hbw.1
  have hfull := Sp_full (mid := mid) (last := last)
  have hlastS : Sp mid last (mid.length + 1) = Sp mid last mid.length + 1 := by
    rw [Sp_succ mid.length (by omega)]
    have : (mid ++ [last]).getD mid.length true = last := by
      rw [getD_eq_getElem?_getD, getElem?_append_right (le_refl _)]; simp
    rw [this, hlast]; rfl
  let col : ℕ → Color := fun i =>
    if i = 0 then c3 else if i = mid.length + 1 then c0 else if i % 2 = 1 then c1 else c3
  have hring : ∀ p, p + 1 < rq mid last + 1 → fB p ≠ fB (p + 1) := by
    intro p hp; simp only [fB]; split_ifs <;> first | decide | omega | contradiction
  have hwrap : fB (rq mid last) ≠ fB 0 := by
    simp only [fB]; split_ifs <;> first | decide | omega | contradiction
  have hprop := proper_of (last := last) hm (f := fB) (col := col) (h := c2) hring hwrap
    (by simp [col, fB])
    (by
      intro i h1 hi q hlo hhi
      have := Sp_steps hm hbw h1 hi
      by_cases hil : i = mid.length + 1
      · subst hil
        rw [show mid.length + 1 - 1 = mid.length by omega] at hlo this
        simp only [col, fw, fB]
        split_ifs <;> first | decide | omega | contradiction
      · have hmono := Sp_mono (mid := mid) (last := last) (show i ≤ mid.length by omega)
        simp only [col, fw, fB]
        split_ifs <;> first | decide | omega | contradiction)
    (by intro i hi; simp only [col]; split_ifs <;> first | decide | omega | contradiction)
    (by simp [col])
    (by intro i hi; simp only [col]; split_ifs <;> decide)
  exact ⟨col, hprop, hring, hwrap⟩

theorem nt_B (hlast : last = false) (hodd : (mid.length + 2) % 2 = 1) :
    NT (mwProg mid last) (trace ((range (rq mid last + 1)).map fB)) := by
  have hR := rq_ge mid last
  obtain ⟨col, hprop, hring, hwrap⟩ := ext_B hm hbw hlast hodd
  refine ⟨_, hprop, ?_, ?_⟩
  · rw [cprsize_mw, rl_gx _ _ _ _ _ (by omega)]
    exact zero_notin_trace _ fB (by omega) hring
      (by rw [show rq mid last + 1 - 1 = rq mid last by omega]; exact hwrap)
  · rw [cprsize_mw, rl_gx _ _ _ _ _ (by omega)]

omit hm hbw in
theorem kc_of_map {P : List Color → Prop} {et : List Color} (g : EdgePerm)
    (h : KempeCoclosure P (et.map g)) : KempeCoclosure P et := by
  intro P₁ hP₁ hP₁et
  exact h P₁ hP₁ ((hP₁ et hP₁et).1 g)

/-- **The mixed wheel trace theorem**: every ring coloring that the spider contract allows (even
positions one color `B`, odd positions not `B`) is, up to one Kempe change, the ring of a coloring
of the whole configuration.  Needs the last wheel face to be a pentagon. -/
theorem kc_wheel (hlast : last = false) {f : ℕ → Color} {B : Color}
    (hev : ∀ p < rq mid last + 1, p % 2 = 0 → f p = B)
    (hod : ∀ p < rq mid last + 1, p % 2 = 1 → f p ≠ B) :
    KempeCoclosure (NT (mwProg mid last)) (trace ((range (rq mid last + 1)).map f)) := by
  have hR := rq_ge mid last
  have hl1 := length_pos_of_ne_nil hm
  have hRe := hbw.1
  by_cases hgood : (mid.length + 2) % 2 = 0 ∨ ∃ p q, p < rq mid last + 1 ∧ q < rq mid last + 1 ∧
      p % 2 = 1 ∧ q % 2 = 1 ∧ f p ≠ f q
  · intro P' _ hP'
    exact ⟨_, nt_of_good hm hbw hev hod hgood, hP'⟩
  · push Not at hgood
    obtain ⟨hodd, hall⟩ := hgood
    set R := rq mid last + 1 with hRdef
    have htr : trace ((range R).map f) = replicate R (B + f 1) := by
      rw [tr_eq R (by omega) f (fun _ => B + f 1)]
      · simp
      · intro i hi
        simp only [fw]
        rw [if_neg (by omega)]
        rcases Nat.mod_two_eq_zero_or_one i with h | h
        · rw [if_neg (by omega), hev i hi h, hall (i + 1) 1 (by omega) (by omega) (by omega) rfl]
        · by_cases hi1 : i + 1 = R
          · rw [if_pos hi1, hev 0 (by omega) rfl, hall i 1 hi (by omega) h rfl, add_comm]
          · rw [if_neg hi1, hev (i + 1) (by omega) (by omega), hall i 1 hi (by omega) h rfl,
              add_comm]
    have hs : B + f 1 ≠ 0 := by
      intro h0; exact hod 1 (by omega) rfl ((add_eq_zero_iff' _ _).mp h0).symm
    obtain ⟨g, hg⟩ : ∃ g : EdgePerm, g (B + f 1) = c2 := by
      revert hs; generalize B + f 1 = s; revert s; decide
    rw [htr]
    apply kc_of_map g
    rw [map_replicate, hg]
    obtain ⟨k, hk⟩ : ∃ k, R = 2 * k := ⟨R / 2, by omega⟩
    rw [hk]
    apply kc_rep _ k (by omega)
    · intro a l ha hl hal hne
      have := nt_A hm hbw ha hl (by omega) (by omega)
      rwa [trace_fA (by omega) (by omega) ha hl (by omega), ← hRdef, hk] at this
    · have := nt_B hm hbw hlast (by omega)
      rwa [trace_fB (by omega) (by omega), ← hRdef, hk] at this

end

end MW
end FourColor

import FourColorGeometry.MW.MWReducer

/-! # Mixed wheels: contract colorings put every outer corner in the hub class

Every spider edge is a kernel edge of the program (`mem_mwC_wheel`, `mem_mwC_hub`), every outer
corner is a foot of some leg (`foot_cover`), and odd ring names have an even ring neighbor.  So a
coloring of the contracted map gives a ring coloring with all even names one color (the hub's)
and odd names a different color; `kc_wheelN` then gives the coclosure condition. -/

namespace FourColor
namespace MW

open _root_.List Hypermap

variable {mid : List Bool} {last : Bool}

/-! ### Kernel edges that are there -/

theorem mwC_R {R : ℕ} (hR : R = rq mid last + 1) :
    mwC mid last = [(1, R), (0, R), (2, R), (0, R + 1), (R - 1, R + 1), (R, R + 1)] ++
      cMid R (R - 1) 1 mid ++ cLast R (mid.length + 1) last ++ cHub R mid.length := by
  subst hR; rfl

theorem mem_cMid (R : ℕ) (hR : R = rq mid last + 1) : ∀ (m : List Bool) (k q : ℕ), mid.drop k = m →
    q = R - 1 - Sp mid last k → ∀ j x, k + 1 ≤ j → j ≤ mid.length + 1 →
    R - Sp mid last j ≤ x → x ≤ R - Sp mid last (j - 1) →
    (k + 2 ≤ j ∨ x + 1 < R - Sp mid last (j - 1)) →
    (j ≤ mid.length ∨ R - Sp mid last (j - 1) ≤ x + 1) →
    (x, R + j) ∈ cMid R q (k + 1) m
  | [], k, q, hd, hq, j, x, h1, h2, h3, h4, h5, h6 => by
    exfalso
    have : mid.length ≤ k := by
      by_contra hc
      have := congrArg length hd; simp at this; omega
    omega
  | b :: m, k, q, hd, hq, j, x, h1, h2, h3, h4, h5, h6 => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at h4 h5 h6
    obtain ⟨hb, hk⟩ := getD_mid (last := last) hd
    have hs := Sp_succ (mid := mid) (last := last) k (by omega)
    rw [hb] at hs
    have hfull := Sp_full (mid := mid) (last := last)
    have rqg := rq_ge mid last
    have m1 := Sp_mono (mid := mid) (last := last) (show k + 1 ≤ j' + 1 by omega)
    have m2 := Sp_mono (mid := mid) (last := last) (show j' + 1 ≤ mid.length + 1 by omega)
    have m3 := Sp_mono (mid := mid) (last := last) (show k + 1 ≤ mid.length + 1 by omega)
    have m4 := Sp_mono (mid := mid) (last := last) (show j' ≤ j' + 1 by omega)
    have m5 := Sp_mono (mid := mid) (last := last) (show k ≤ j' by omega)
    have pkv : pk b = if b then 2 else 1 := rfl
    have ih := mem_cMid R hR m (k + 1) (q - pk b) (drop_tail hd) (by
      cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at pkv <;> omega)
    by_cases hj1 : j' = k
    · subst hj1
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at pkv; omega
      | true =>
        simp only [ite_true] at pkv
        simp only [cMid, mem_append, mem_cons, Prod.mk.injEq, not_mem_nil, or_false, and_true, true_and]
        left; omega
    · by_cases hj2 : j' = k + 1 ∧ R - Sp mid last (k + 1) ≤ x + 1
      · obtain ⟨rfl, hx⟩ := hj2
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ite_false] at pkv
          simp only [cMid, mem_append, mem_cons, Prod.mk.injEq, not_mem_nil, or_false, and_true, true_and]
          left; omega
        | true =>
          simp only [ite_true] at pkv
          simp only [cMid, mem_append, mem_cons, Prod.mk.injEq, not_mem_nil, or_false, and_true, true_and]
          left; omega
      · have hrec := ih (j' + 1) x (by omega) h2 h3 (by simp only [Nat.add_sub_cancel]; omega)
          (by
            simp only [Nat.add_sub_cancel]
            by_cases e : j' = k + 1
            · subst e; right; omega
            · left; omega)
          (by simp only [Nat.add_sub_cancel]; omega)
        cases b with
        | false =>
          simp only [cMid, mem_append]; right
          exact hrec
        | true =>
          simp only [cMid, mem_append]; right
          exact hrec

section
variable (hm : mid ≠ [])
include hm

/-- **every ring–wheel adjacency is a kernel edge of the program** (any face word) -/
theorem mem_mwC_wheel {j x : ℕ} (hj : j < mid.length + 2) (hw : WAdj mid last (rq mid last + 1) j x) :
    (x, rq mid last + 1 + j) ∈ mwC mid last := by
  have hl1 := length_pos_of_ne_nil hm
  have rqg := rq_ge mid last
  have hfull := Sp_full (mid := mid) (last := last)
  obtain ⟨R, hR⟩ : ∃ R, R = rq mid last + 1 := ⟨_, rfl⟩
  rw [← hR] at hw ⊢
  rw [mwC_R hR]
  obtain ⟨hx, hw⟩ := hw
  rcases hw with ⟨rfl, h⟩ | ⟨hj1, lo, hi⟩
  · apply mem_append_left; apply mem_append_left; apply mem_append_left
    simp only [mem_cons, Prod.mk.injEq, not_mem_nil, or_false]; omega
  · have hjm := Sp_mono (mid := mid) (last := last) (show j ≤ mid.length + 1 by omega)
    have hjm1 := Sp_mono (mid := mid) (last := last) (show j - 1 ≤ j by omega)
    have hst : Sp mid last (j - 1) < Sp mid last j ∧ Sp mid last j ≤ Sp mid last (j - 1) + 2 ∧
        Sp mid last j ≤ rq mid last - 1 := by
      refine ⟨?_, ?_, Sp_le_R hm hj⟩
      · have := Sp_lt (mid := mid) (last := last) (j - 1) (by omega)
        rwa [show j - 1 + 1 = j by omega] at this
      · have := Sp_le_two (mid := mid) (last := last) (j - 1)
        rwa [show j - 1 + 1 = j by omega] at this
    simp only [xe] at lo hi
    split_ifs at lo hi with hx0
    · subst hx0
      have hj1' : j = 1 := by
        by_contra hne
        have := Sp_lt (mid := mid) (last := last) 0 (by omega)
        simp only [zero_add] at this
        have := Sp_mono (mid := mid) (last := last) (show 1 ≤ j - 1 by omega)
        rw [Sp_zero] at *; omega
      subst hj1'
      apply mem_append_left; apply mem_append_left; apply mem_append_left
      simp
    · by_cases hc : j = 1 ∧ x = R - 1
      · obtain ⟨rfl, rfl⟩ := hc
        apply mem_append_left; apply mem_append_left; apply mem_append_left
        simp
      · by_cases hbot : j = mid.length + 1 ∧ x + 1 < R - Sp mid last mid.length
        · -- the last face is a hexagon: its third ring name is 2
          obtain ⟨rfl, hb⟩ := hbot
          have hs := Sp_succ (mid := mid) (last := last) mid.length (by omega)
          have hg : (mid ++ [last]).getD mid.length true = last := by
            rw [getD_eq_getElem?_getD, getElem?_append_right (le_refl _)]; simp
          rw [hg] at hs
          simp only [Nat.add_sub_cancel] at hi lo
          cases last with
          | false => simp only [pk, Bool.false_eq_true, ite_false] at hs; omega
          | true =>
            simp only [pk, ite_true] at hs
            obtain rfl : x = 2 := by omega
            apply mem_append_left; apply mem_append_right; simp [cLast]
        · apply mem_append_left; apply mem_append_left; apply mem_append_right
          have := mem_cMid R hR mid 0 (R - 1) (by simp) (by rw [Sp_zero]; rfl) j x (by omega) (by omega) lo hi
            (by
              by_cases e : j = 1
              · subst e; right; rw [show 1 - 1 = 0 by rfl, Sp_zero]; omega
              · left; omega)
            (by
              by_cases e : j = mid.length + 1
              · subst e; right; simp only [Nat.add_sub_cancel]; omega
              · left; omega)
          exact this

end

theorem mem_cych (hub R : ℕ) : ∀ j t, 1 ≤ t → t + 1 ≤ j → (hub, R + t) ∈ cych hub R j
  | 0, t, h1, h2 => absurd h2 (by omega)
  | 1, t, h1, h2 => absurd h2 (by omega)
  | j + 2, t, h1, h2 => by
    simp only [cych, mem_cons]
    by_cases e : t = j + 1
    · left; subst e; rfl
    · right; exact mem_cych hub R (j + 1) t h1 (by omega)

theorem mem_mwC_hub (hm : mid ≠ []) {j : ℕ} (hj : j < mid.length + 2) :
    (rq mid last + 1 + j, rq mid last + 1 + (mid.length + 2)) ∈ mwC mid last ∨
      (rq mid last + 1 + (mid.length + 2), rq mid last + 1 + j) ∈ mwC mid last := by
  have hl1 := length_pos_of_ne_nil hm
  obtain ⟨R, hR⟩ : ∃ R, R = rq mid last + 1 := ⟨_, rfl⟩
  rw [← hR, mwC_R hR]
  rw [show R + (mid.length + 2) = R + mid.length + 2 by omega]
  rcases (show j = 0 ∨ (1 ≤ j ∧ j < mid.length) ∨ j = mid.length ∨ j = mid.length + 1 by omega) with
    rfl | ⟨h1, h2⟩ | rfl | rfl
  · left; apply mem_append_right; simp [cHub]
  · right; apply mem_append_right; simp only [cHub, mem_append]; right
    exact mem_cych _ R mid.length j h1 (by omega)
  · left; apply mem_append_right; simp [cHub, show mid.length ≠ 0 by omega]
  · left; apply mem_append_right; simp only [cHub, mem_append, mem_cons]; left; left
    rw [show R + (mid.length + 1) = R + mid.length + 1 by omega]

/-! ### Ring edges -/

theorem mem_eMid_ring (R : ℕ) : ∀ (m : List Bool) (q i y : ℕ), q - (m.map pk).sum < y → y ≤ q →
    (y, y - 1) ∈ eMid R q i m
  | [], q, i, y, h1, h2 => by simp at h1; omega
  | true :: m, q, i, y, h1, h2 => by
    have e : ((true :: m).map pk).sum = 2 + (m.map pk).sum := by simp [pk]
    rw [e] at h1
    by_cases hy : y = q ∨ y = q - 1
    · simp only [eMid, mem_append, mem_cons, Prod.mk.injEq, not_mem_nil, or_false]
      left; omega
    · simp only [eMid, mem_append]; right
      exact mem_eMid_ring R m (q - 2) (i + 1) y (by omega) (by omega)
  | false :: m, q, i, y, h1, h2 => by
    have e : ((false :: m).map pk).sum = 1 + (m.map pk).sum := by simp [pk]
    rw [e] at h1
    by_cases hy : y = q
    · subst hy; simp [eMid]
    · simp only [eMid, mem_append]; right
      exact mem_eMid_ring R m (q - 1) (i + 1) y (by omega) (by omega)

theorem ring_mwE {y : ℕ} (h1 : 1 ≤ y) (h2 : y < rq mid last + 1) :
    (y, y - 1) ∈ mwE mid last ∨ (y - 1, y) ∈ mwE mid last := by
  have hrq : rq mid last = 1 + (mid.map pk).sum + pk last := rfl
  obtain ⟨R, hR⟩ : ∃ R, R = rq mid last + 1 := ⟨_, rfl⟩
  rw [← hR] at h2
  rw [mwE_R hR]
  by_cases hy : y ≤ 2
  · rcases (show y = 1 ∨ y = 2 by omega) with rfl | rfl
    · left; simp
    · right; simp
  · by_cases h3 : y = 3 ∧ last = true
    · obtain ⟨rfl, rfl⟩ := h3
      left; apply mem_append_left; apply mem_append_right; simp [eLast]
    · left; apply mem_append_left; apply mem_append_left; apply mem_append_right
      refine mem_eMid_ring R mid (R - 1) 1 y ?_ (by omega)
      cases last with
      | false => simp only [pk, Bool.false_eq_true, ite_false] at hrq; omega
      | true =>
        simp only [pk, ite_true] at hrq
        have : y ≠ 3 := fun e => h3 ⟨e, rfl⟩
        omega

/-! ### Every outer corner is a foot -/

section
variable (hm : mid ≠ []) (hbw : BW mid last)
include hm hbw

theorem foot_cover {x : ℕ} (hx : x < rq mid last + 1) (hxe : x % 2 = 0) :
    ∃ j < mid.length + 2, legB mid last j = true ∧ WAdj mid last (rq mid last + 1) j x := by
  have rqg := rq_ge mid last
  have hfull := Sp_full (mid := mid) (last := last)
  have hRe := hbw.1
  by_cases hx2 : x ≤ 2
  · exact ⟨0, by omega, rfl, hx, Or.inl ⟨rfl, hx2⟩⟩
  · -- `y = R - x` lies in a step `Sp (j-1) ≤ y < Sp j`
    obtain ⟨j, hj1, hjN, hlo, hhi⟩ := find_step (Sp mid last) (rq mid last + 1 - x + 1) (mid.length + 1)
      (by rw [Sp_zero]; omega) (by rw [hfull]; omega)
    have hst := Sp_steps hm hbw hj1 (show j < mid.length + 2 by omega)
    have hbwj := hbw.2 j hj1 (by omega)
    by_cases hl : legB mid last j = true
    · refine ⟨j, by omega, hl, hx, Or.inr ⟨hj1, ?_, ?_⟩⟩ <;> simp only [xe, show x ≠ 0 by omega, if_false] <;>
        omega
    · -- not a leg: the left corner is even and the previous face is a leg covering `x`
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp only [legB, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', not_and, Bool.not_eq_false]
        at hl
      simp only [Nat.add_sub_cancel] at hlo hhi hst hbwj
      by_cases hev : Sp mid last j' % 2 = 0
      · have hprev := hl hev
        have hy : rq mid last + 1 - x = Sp mid last j' := by
          by_contra hne
          have : Sp mid last (j' + 1) ≤ Sp mid last j' + 2 := hst.2.1
          omega
        have hj' : 1 ≤ j' := by
          by_contra h0
          obtain rfl : j' = 0 := by omega
          rw [Sp_zero] at hy; omega
        have hst' := Sp_steps hm hbw hj' (show j' < mid.length + 2 by omega)
        refine ⟨j', by omega, hprev, hx, Or.inr ⟨hj', ?_, ?_⟩⟩ <;>
          simp only [xe, show x ≠ 0 by omega, if_false] <;> omega
      · exfalso
        have : Sp mid last (j' + 1) = Sp mid last j' + 2 := by omega
        exact hev (hbwj this)

end

/-! ### Contract colorings -/

theorem spS_comm {R n x y : ℕ} (h : SpS mid last R n x y) : SpS mid last R n y x := Or.symm h

section
variable (hm : mid ≠ []) (hbw : BW mid last)
include hm hbw

/-- **A coloring of the contracted mixed wheel gives a ring coloring whose even names all
have the hub's color and whose odd names do not.** -/
theorem mw_cc_ring {c : (cpmap (mwProg mid last)).Dart → Color}
    (hc : (cpmap (mwProg mid last)).map.CcColoring
      (listMask (cfcontractMask (cfMW mid last)) (ctrenum (mwProg mid last))) c) :
    ∃ g : ℕ → Color, (cpmap (mwProg mid last)).cpring.map c = (range (rq mid last + 1)).map g ∧
      (∀ x < rq mid last + 1, x % 2 = 0 → g x = g (rq mid last + 1 + (mid.length + 2))) ∧
      (∀ x < rq mid last + 1, x % 2 = 1 → g x ≠ g (rq mid last + 1 + (mid.length + 2))) := by
  classical
  have hcfg : ConfigProg (mwProg mid last) := mw_isConfig mid last hm
  have rqg := rq_ge mid last
  have hRe := hbw.1
  set R := rq mid last + 1 with hRdef
  set n := mid.length + 2 with hndef
  have hN : cprsize (mwProg mid last) + cpksize (mwProg mid last) = R + (n + 1) := by
    rw [cprsize_mw, cpksize_mw]
  have hLl : ((cpmap (mwProg mid last)).cpring ++ cpker (mwProg mid last)).length = R + (n + 1) := by
    rw [length_L hcfg, hN]
  let g : ℕ → Color := fun p => if h : p < R + (n + 1) then
    c (((cpmap (mwProg mid last)).cpring ++ cpker (mwProg mid last))[p]'(by rw [hLl]; exact h)) else 0
  have hg : ∀ p (hp : p < ((cpmap (mwProg mid last)).cpring ++ cpker (mwProg mid last)).length),
      c ((cpmap (mwProg mid last)).cpring ++ cpker (mwProg mid last))[p] = g p := by
    intro p hp; simp only [g, dif_pos (show p < R + (n + 1) by omega)]
  -- spider edges that are kernel edges join equal colors
  have hEq : ∀ a b, (a, b) ∈ mwC mid last → SpS mid last R n a b → g a = g b := by
    intro a b hab hsp
    obtain ⟨i, hi, hget⟩ := mem_iff_getElem.mp hab
    have hgetD : (mwC mid last).getD i (0, 0) = (a, b) := by
      rw [getD_eq_getElem?_getD, getElem?_eq_getElem hi, hget]; rfl
    have hiCC : i ∈ mwCC mid last := mem_mwCC.mpr ⟨hi, by rw [hgetD]; exact hsp⟩
    have hbit := (mask_mw hm i).mpr hiCC
    have hlt : i < ctrmsize (mwProg mid last) := by rw [ctrmsize_mw hm]; exact hi
    obtain ⟨a', b', ha, hb, hab', ba, bb, hcab⟩ := ccColoring_band hcfg hc hlt hbit
    rw [hg a' ha, hg b' hb] at hcab
    rw [hLl] at ha hb
    rw [bandL_mw hm hi ha, hgetD] at ba; rw [bandL_mw hm hi hb, hgetD] at bb
    simp only at ba bb
    rcases ba with rfl | rfl <;> rcases bb with h2 | h2
    · exact absurd h2.symm hab'
    · rw [h2] at hcab; exact hcab
    · rw [h2] at hcab; exact hcab.symm
    · exact absurd h2.symm hab'
  -- adjacent names not joined by a spider edge get different colors
  have hne : ∀ k p, k < R + (n + 1) → p < R + (n + 1) →
      ((adjRows (mwProg mid last)).getD k []).getD p false = true → ¬ SpS mid last R n k p →
      g k ≠ g p := by
    intro k p hk hp hbit hns heq
    have hbit' : (adjRow (mwProg mid last) k).getD p false = true := by
      unfold adjRows at hbit; rw [hN, getD_map_range, if_pos hk] at hbit; exact hbit
    obtain ⟨i, hi, hmk, bk, bp⟩ := ccColoring_link hcfg hc (by rw [hN]; exact hk)
      (by rw [hN]; exact hp) hbit' (by rw [hg k (by omega), hg p (by omega)]; exact heq)
    have hiC := (mask_mw hm i).mp hmk
    have hiL := (mem_mwCC.mp hiC).1
    have hsp := (mem_mwCC.mp hiC).2
    rw [bandL_mw hm hiL hk] at bk; rw [bandL_mw hm hiL hp] at bp
    apply hns
    rcases bk with h1 | h1 <;> rcases bp with h2 | h2
    · rw [h1, h2] at hbit
      exact absurd (rows_str hm hbit) (fun hs => str_irrefl hs)
    · rw [h1, h2]; exact hsp
    · rw [h1, h2]; exact spS_comm hsp
    · rw [h1, h2] at hbit
      exact absurd (rows_str hm hbit) (fun hs => str_irrefl hs)
  -- legs have the hub color
  have hleg : ∀ j < n, legB mid last j = true → g (R + j) = g (R + n) := by
    intro j hj hl
    have hsp : SpS mid last R n (R + j) (R + n) :=
      Or.inr ⟨by omega, by omega, by simpa using hl, Or.inl rfl⟩
    rcases mem_mwC_hub (last := last) hm hj with h | h
    · exact hEq _ _ h hsp
    · exact (hEq _ _ h (spS_comm hsp)).symm
  -- even ring names have the hub color
  have hev : ∀ x < R, x % 2 = 0 → g x = g (R + n) := by
    intro x hx hxe
    obtain ⟨j, hj, hl, hw⟩ := foot_cover hm hbw hx hxe
    have hsp : SpS mid last R n x (R + j) :=
      Or.inl ⟨by omega, by omega, by simpa using hl, Or.inr ⟨hx, hxe, by simpa using hw⟩⟩
    rw [← hleg j hj hl]
    exact hEq _ _ (mem_mwC_wheel hm hj hw) hsp
  refine ⟨g, ?_, hev, ?_⟩
  · have hR : (cpmap (mwProg mid last)).cpring.length = R := by rw [size_ring_cpmap, cprsize_mw]
    apply ext_getElem (by simp [hR])
    intro i h1 h2
    simp only [getElem_map, getElem_range]
    have hi : i < ((cpmap (mwProg mid last)).cpring ++ cpker (mwProg mid last)).length := by
      rw [hLl]; simp at h2; omega
    rw [← hg i hi, getElem_append_left]
  · intro x hx hxo heq
    have h1 : 1 ≤ x := by omega
    rw [← hev (x - 1) (by omega) (by omega)] at heq
    have hbit := str_rows (last := last) hm (k := x) (p := x - 1) (by omega) (by omega)
      ((ring_mwE h1 hx).symm)
    exact hne x (x - 1) (by omega) (by omega) hbit (by unfold SpS SpE; omega) heq

/-- **The coclosure condition for the spider contract**: one Kempe change when the last face is a
pentagon, none when the hub degree is even. -/
theorem mw_hco (hk : last = false ∨ (mid.length + 2) % 2 = 0) : ∀ et : List Color,
    (cfmap (cfMW mid last)).map.CcRingTrace (cfcontract (cfMW mid last)) (cfring (cfMW mid last)).reverse et →
    KempeCoclosure ((cfmap (cfMW mid last)).map.RingTrace (cfring (cfMW mid last)).reverse) et := by
  intro et ⟨k, hk', het⟩
  change (cpmap (mwProg mid last)).map.CcColoring
    (listMask (cfcontractMask (cfMW mid last)) (ctrenum (mwProg mid last))) k at hk'
  change et = trace ((cpmap (mwProg mid last)).cpring.reverse.reverse.map k) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (mwProg mid last)).map.RingTrace
    (cpmap (mwProg mid last)).cpring.reverse.reverse) et
  rw [List.reverse_reverse, het]
  obtain ⟨g, hmap, hev, hod⟩ := mw_cc_ring hm hbw hk'
  erw [hmap]
  have key : KempeCoclosure (NTf (mwProg mid last)) (trace ((range (rq mid last + 1)).map g)) := by
    rcases hk with hl | he
    · exact kc_wheelN hm hbw hl hev hod
    · exact fun P' _ hP' => ⟨_, ntf_of_good hm hbw hev hod (Or.inl he), hP'⟩
  intro P' hP' hP'et
  obtain ⟨e', hN, hP⟩ := key P' hP' hP'et
  exact ⟨e', ringTrace_of_NTf (mw_isConfig mid last hm) hN, hP⟩

/-- **A wheel `w_0` hexagon, any faces `mid`, last face `last`, satisfying the parity condition, whose
last face is not a leg, and which either ends in a pentagon or has even hub degree, does not embed
in a minimal counterexample.** -/
theorem not_embed_mw' (hlw : legB mid last (mid.length + 1) = false) (hk : last = false ∨ (mid.length + 2) % 2 = 0)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfMW mid last)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfMW mid last)).map Gm h
      {z | (cfmap (cfMW mid last)).map.Kernel (cfring (cfMW mid last)) z}) : False :=
  not_embed_mw_of_coclosure hm hbw.1 hlw (mw_hco hm hbw hk) hmin hpre

end

/-- **A mixed wheel (normal form: `w_0` a hexagon, the last wheel face a pentagon) does not
embed in a minimal counterexample.** -/
theorem not_embed_mw (hm : mid ≠ []) (hbw : BW mid last) (hlast : last = false)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfMW mid last)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfMW mid last)).map Gm h
      {z | (cfmap (cfMW mid last)).map.Kernel (cfring (cfMW mid last)) z}) : False :=
  not_embed_mw' hm hbw (legB_lastw hbw hlast) (Or.inl hlast) hmin hpre

end MW
end FourColor

import FourColorGeometry.MW.MWGood
import FourColorGeometry.Sym.KcRot

/-! # Mixed wheels in the port's forward ring order (ring names `0, 1, …, R-1`)

The port's reducibility statement reads ring colors along `cpring` (names in increasing order).
`NTf`: traces of proper name colorings read that way; `ringTrace_of_NTf`: they are ring traces.
`kc_wheelN`: the one-Kempe-change theorem in this order, for words whose first two faces after
`w_0` are a pentagon pair (then the special corner is ring name 0, between `w_0` and that pair). -/

namespace FourColor
namespace MW

open _root_.List Color StromquistPort

/-- traces of proper name colorings, ring read forwards -/
def NTf (cp : CProg) (et : List Color) : Prop :=
  ∃ g : ℕ → Color, Proper (cpE cp) g ∧ et = trace ((range (cprsize cp)).map g)

theorem ringTrace_of_NTf {cp : CProg} (hcfg : ConfigProg cp) {et : List Color} (h : NTf cp et) :
    (cpmap cp).map.RingTrace (cpmap cp).cpring et := by
  obtain ⟨g, hg, rfl⟩ := h
  have hcp := ConfigProg.ryh hcfg
  have hLl := length_L hcfg
  obtain ⟨c, hc, hcL⟩ := coloring_of_names hcfg g (by
    intro a b ha hb hab
    rw [adjRow_getD cp hcp _ _ hb] at hab
    simp only [nbr, any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hab
    obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hab
    · have := hg e he; rw [h1, h2] at this; exact Ne.symm this
    · have := hg e he; rw [h1, h2] at this; exact this)
  refine ⟨c, hc, ?_⟩
  rw [cpring_map_eq c]
  congr 1
  apply map_congr_left
  intro p hp
  have hp' : p < ((cpmap cp).cpring ++ cpker cp).length := by
    rw [hLl]; simp at hp; omega
  rw [dif_pos hp', hcL p hp']

/-! ### Names ↔ positions -/

theorem posn_lt {R x : ℕ} (hR : 3 ≤ R) (hx : x < R) : posn R x < R := by
  unfold posn; split_ifs <;> omega

theorem posn_posn {R x : ℕ} (hR : 3 ≤ R) (hx : x < R) : posn R (posn R x) = x := by
  unfold posn; split_ifs <;> omega

theorem posn_par {R x : ℕ} (hR : 3 ≤ R) (hRe : R % 2 = 0) (hx : x < R) :
    posn R x % 2 = x % 2 := by
  unfold posn; split_ifs <;> omega

theorem map_posn (R : ℕ) (hR : 3 ≤ R) (fn : ℕ → Color) :
    (range R).map (fun x => fn (posn R (posn R x))) = (range R).map fn :=
  map_congr_left (fun x hx => by rw [posn_posn hR (by simpa using hx)])

variable {mid : List Bool} {last : Bool}

theorem ntf_of_ext {f col : ℕ → Color} {h : Color}
    (hp : Proper (cpE (mwProg mid last)) (gx (rq mid last + 1) (mid.length + 2) f col h)) :
    NTf (mwProg mid last) (trace ((range (rq mid last + 1)).map (fun x => f (posn (rq mid last + 1) x)))) := by
  refine ⟨_, hp, ?_⟩
  rw [cprsize_mw]
  congr 1
  exact map_congr_left (fun x hx => by rw [gx_ring (by simpa using hx)])

section
variable (hm : mid ≠ []) (hbw : BW mid last)
include hm hbw

/-- good name colorings extend -/
theorem ntf_of_good {fn : ℕ → Color} {B : Color}
    (hev : ∀ x < rq mid last + 1, x % 2 = 0 → fn x = B)
    (hod : ∀ x < rq mid last + 1, x % 2 = 1 → fn x ≠ B)
    (hgood : (mid.length + 2) % 2 = 0 ∨ ∃ p q, p < rq mid last + 1 ∧ q < rq mid last + 1 ∧
      p % 2 = 1 ∧ q % 2 = 1 ∧ fn p ≠ fn q) :
    NTf (mwProg mid last) (trace ((range (rq mid last + 1)).map fn)) := by
  have hR := rq_ge mid last
  have hl1 := length_pos_of_ne_nil hm
  have hRe := hbw.1
  set R := rq mid last + 1 with hRdef
  have h3 : 3 ≤ R := by omega
  obtain ⟨col, hprop, -, -⟩ := ext_good (f := fun p => fn (posn R p)) (B := B) hm hbw
    (fun p hp he => hev _ (posn_lt h3 hp) (by rw [posn_par h3 hRe hp]; exact he))
    (fun p hp ho => hod _ (posn_lt h3 hp) (by rw [posn_par h3 hRe hp]; exact ho))
    (by
      rcases hgood with h | ⟨p, q, hp, hq, hp1, hq1, hne⟩
      · exact Or.inl h
      · refine Or.inr ⟨posn R p, posn R q, posn_lt h3 hp, posn_lt h3 hq,
          by rw [posn_par h3 hRe hp]; exact hp1, by rw [posn_par h3 hRe hq]; exact hq1, ?_⟩
        rw [posn_posn h3 hp, posn_posn h3 hq]; exact hne)
  have := ntf_of_ext hprop
  rwa [map_posn R h3] at this

theorem ntf_A {a l : ℕ} (ha : a % 2 = 0) (hl : l % 2 = 0) (hal : a + l + 2 ≤ rq mid last + 1)
    (hne : a ≠ 0 ∨ a + l + 2 ≠ rq mid last + 1) :
    NTf (mwProg mid last) (trace ((range (rq mid last + 1)).map (fA a l))) := by
  have hR := rq_ge mid last
  have hl1 := length_pos_of_ne_nil hm
  have hRe := hbw.1
  refine ntf_of_good hm hbw (B := c0) (fun p _ hp => by simp [fA, hp])
    (fun p _ hp => by simp only [fA]; split_ifs <;> first | decide | omega | contradiction) (Or.inr ?_)
  by_cases ha0 : a = 0
  · have h : a + l + 2 ≠ rq mid last + 1 := by omega
    exact ⟨1, a + l + 3, by omega, by omega, rfl, by omega, by
      simp only [fA]; split_ifs <;> first | decide | omega | contradiction⟩
  · exact ⟨1, a + 1, by omega, by omega, rfl, by omega, by
      simp only [fA]; split_ifs <;> first | decide | omega | contradiction⟩

/-! ### Rotation by two ring places -/

def sh2 (R x : ℕ) : ℕ := if x + 2 < R then x + 2 else x + 2 - R
def ush2 (R x : ℕ) : ℕ := if x < 2 then x + R - 2 else x - 2

omit hm hbw in
theorem rot2_map {R : ℕ} (hR : 2 ≤ R) (f : ℕ → Color) :
    ((range R).map f).rotate 2 = (range R).map (fun x => f (sh2 R x)) := by
  apply ext_getElem (by simp)
  intro k h1 h2
  simp only [length_rotate, length_map, length_range] at h1
  rw [getElem_rotate, getElem_map, getElem_map, getElem_range, getElem_range]
  congr 1
  simp only [length_map, length_range, sh2]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **The mixed wheel trace theorem, forward ring order** (last wheel face a pentagon). -/
theorem kc_wheelN (hlast : last = false) {fn : ℕ → Color} {B : Color}
    (hev : ∀ x < rq mid last + 1, x % 2 = 0 → fn x = B)
    (hod : ∀ x < rq mid last + 1, x % 2 = 1 → fn x ≠ B) :
    KempeCoclosure (NTf (mwProg mid last)) (trace ((range (rq mid last + 1)).map fn)) := by
  have hR := rq_ge mid last
  have hl1 := length_pos_of_ne_nil hm
  have hRe := hbw.1
  by_cases hgood : (mid.length + 2) % 2 = 0 ∨ ∃ p q, p < rq mid last + 1 ∧ q < rq mid last + 1 ∧
      p % 2 = 1 ∧ q % 2 = 1 ∧ fn p ≠ fn q
  · intro P' _ hP'
    exact ⟨_, ntf_of_good hm hbw hev hod hgood, hP'⟩
  · push Not at hgood
    obtain ⟨hodd, hall⟩ := hgood
    set R := rq mid last + 1 with hRdef
    have htr : trace ((range R).map fn) = replicate R (B + fn 1) := by
      rw [tr_eq R (by omega) fn (fun _ => B + fn 1)]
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
    have hs : B + fn 1 ≠ 0 := by
      intro h0; exact hod 1 (by omega) rfl ((add_eq_zero_iff' _ _).mp h0).symm
    obtain ⟨g, hg⟩ : ∃ g : EdgePerm, g (B + fn 1) = c2 := by
      revert hs; generalize B + fn 1 = s; revert s; decide
    rw [htr]
    apply kc_of_map g
    rw [map_replicate, hg]
    have h3 : 3 ≤ R := by omega
    have hsh : ∀ x < R, sh2 R x < R ∧ sh2 R x % 2 = x % 2 ∧ ush2 R (sh2 R x) = x := by
      intro x hx; simp only [sh2, ush2]; split_ifs <;> omega
    apply Sym.kempeCoclosure_of_rotate 2 (Q := fun x => ∃ y, NTf (mwProg mid last) y ∧ x = y.rotate 2)
      (fun x h => h)
    rw [rotate_replicate]
    obtain ⟨k, hk⟩ : ∃ k, R = 2 * k := ⟨R / 2, by omega⟩
    rw [hk]
    apply kc_rep _ k (by omega)
    · intro a l ha hl hal hne
      have hgA : NTf (mwProg mid last) (trace ((range R).map (fun x => fA a l (ush2 R x)))) := by
        refine ntf_of_good hm hbw (B := c0) (fun x hx he => ?_) (fun x hx ho => ?_) (Or.inr ?_)
        · simp only [fA, ush2]; split_ifs <;> first | rfl | omega
        · simp only [fA, ush2]; split_ifs <;> first | decide | omega
        · have hw : ∃ p q, p < R ∧ q < R ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ fA a l p ≠ fA a l q := by
            by_cases ha0 : a = 0
            · exact ⟨1, a + l + 3, by omega, by omega, rfl, by omega, by
                simp only [fA]; split_ifs <;> first | decide | omega | contradiction⟩
            · exact ⟨1, a + 1, by omega, by omega, rfl, by omega, by
                simp only [fA]; split_ifs <;> first | decide | omega | contradiction⟩
          obtain ⟨p, q, hp, hq, hp1, hq1, hne⟩ := hw
          refine ⟨sh2 R p, sh2 R q, (hsh p hp).1, (hsh q hq).1, by rw [(hsh p hp).2.1]; exact hp1,
            by rw [(hsh q hq).2.1]; exact hq1, ?_⟩
          simp only [(hsh p hp).2.2, (hsh q hq).2.2]; exact hne
      refine ⟨_, hgA, ?_⟩
      rw [← trace_rotate, rot2_map (by omega), show 2 * k = R from hk.symm,
        ← trace_fA (R := R) (by omega) (by omega) ha hl (by omega)]
      congr 1
      apply map_congr_left
      intro x hx
      rw [(hsh x (by simpa using hx)).2.2]
    · have hgB : NTf (mwProg mid last) (trace ((range R).map (fun x => fB (posn R x)))) := by
        obtain ⟨col, hprop, -, -⟩ := ext_B hm hbw hlast (by omega)
        exact ntf_of_ext hprop
      refine ⟨_, hgB, ?_⟩
      rw [← trace_rotate, rot2_map (by omega), ← hk, ← trace_fB (R := R) (by omega) (by omega)]
      congr 1
      apply map_congr_left
      intro x hx
      simp only [mem_range] at hx
      simp only [fB, sh2, posn]
      split_ifs <;> first | rfl | omega | contradiction

end

end MW
end FourColor

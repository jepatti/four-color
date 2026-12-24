module

public import Bernhart.Class
public import Wheels.Spider

@[expose] public section

/-!
# Contracting the hub with feet

A neighbor of the hub is a pentagon or a hexagon (`Nb`). It may be a *leg*, which is merged with the hub, and its ring places may be *feet*, which
are merged with a leg that touches them. `go` reads the neighbors one after the other and checks that no two legs and no two feet are next to
each other and that each foot touches a leg. `reducible_of_auto`: if this holds round the hub, and every coloring of the ring that has the color
`0` at all feet belongs, after a renaming of the colors, to a class of colorings that is won, then the wheel is reducible.
-/

namespace Bernhart
open List Fam Fam.Color Fam.Sym Wheels

/-- a neighbor of the hub: is it a hexagon, is it a leg, is its first ring place a foot, is its middle ring place a foot -/
structure Nb where
  hex : Bool
  leg : Bool
  f0 : Bool
  f1 : Bool

namespace Nb

def size (a : Nb) : ℕ := if a.hex then 6 else 5
/-- its ring places: is it the middle place of a hexagon, is it a foot -/
def pl (a : Nb) : List (Bool × Bool) := if a.hex then [(false, a.f0), (true, a.f1)] else [(false, a.f0)]
/-- what the next neighbor has to know: is this one a leg, is its last place a foot -/
def out (a : Nb) : Bool × Bool := (a.leg, if a.hex then a.f1 else a.f0)
def ok (s : Bool × Bool) (a : Nb) : Bool :=
  !(s.1 && a.leg) && !(s.2 && a.f0) && (!a.f0 || s.1 || a.leg) && (!a.hex || (!(a.f0 && a.f1) && (!a.f1 || a.leg)))

end Nb

open Nb

def go (s : Bool × Bool) : List Nb → Option (Bool × Bool)
  | [] => some s
  | a :: N => if a.ok s then go a.out N else none

theorem go_append {s t : Bool × Bool} {N : List Nb} (h : go s N = some t) (M : List Nb) : go s (N ++ M) = go t M := by
  induction N generalizing s with
  | nil => cases h; rfl
  | cons a N ih =>
    simp only [go, cons_append] at h ⊢
    split_ifs at h ⊢ with e
    · exact ih h

/-- sizes of the neighbors -/
def sizes (N : List Nb) : List ℕ := N.map size
/-- the ring places -/
def places (N : List Nb) : List (Bool × Bool) := N.flatMap pl

/-! ### Places and neighbors by number -/

theorem pl_length (a : Nb) : a.pl.length = a.size - 4 := by unfold pl size; split_ifs <;> rfl

theorem places_length (N : List Nb) : (places N).length = (edges (sizes N)).sum := by
  induction N with
  | nil => rfl
  | cons a N ih =>
    simp only [places, sizes, edges, flatMap_cons, length_append, map_cons, sum_cons, pl_length] at ih ⊢
    rw [ih]

theorem st_eq (N : List Nb) (i : ℕ) : (ofSizes (sizes N)).st i = (places (N.take i)).length := by
  rw [places_length]; simp only [ofSizes, sizes, edges, map_take]

theorem places_at {N : List Nb} {i : ℕ} (hi : i < N.length) (j : ℕ) (hj : j < N[i].pl.length) :
    (places N)[(ofSizes (sizes N)).st i + j]? = some (N[i].pl[j]) := by
  have e : places N = places (N.take i) ++ (N[i].pl ++ places (N.drop (i + 1))) := by
    conv_lhs => rw [← take_append_drop i N, drop_eq_getElem_cons hi]
    simp only [places, flatMap_append, flatMap_cons]
  rw [e, st_eq, getElem?_append_right (by omega), Nat.add_sub_cancel_left, getElem?_append_left hj, getElem?_eq_getElem hj]

theorem st_succ {N : List Nb} {i : ℕ} (hi : i < N.length) : (ofSizes (sizes N)).st (i + 1) = (ofSizes (sizes N)).st i + N[i].pl.length := by
  rw [st_eq, st_eq, take_succ_eq_append_getElem hi]
  simp only [places, flatMap_append, flatMap_cons, flatMap_nil, append_nil, length_append]

/-- all neighbors fit to the ones before them -/
theorem go_all {N : List Nb} {s t : Bool × Bool} (h : go s N = some t) :
    (∀ i (hi : i < N.length), N[i].ok (if h0 : i = 0 then s else (N[i - 1]'(by omega)).out) = true) ∧
      ∀ hl : 0 < N.length, t = (N[N.length - 1]'(by omega)).out := by
  induction N generalizing s with
  | nil => exact ⟨fun i hi => by simp at hi, fun hl => by simp at hl⟩
  | cons a N ih =>
    simp only [go] at h
    split_ifs at h with e
    obtain ⟨h1, h2⟩ := ih h
    refine ⟨fun i hi => ?_, fun _ => ?_⟩
    · obtain _ | i := i
      · simpa using e
      · have := h1 i (by simpa using hi)
        obtain _ | i := i
        · simpa using this
        · simpa using this
    · obtain _ | ⟨b, N⟩ := N
      · cases h; rfl
      · have := h2 (by simp); simpa using this

section
variable {N : List Nb} {s : Bool × Bool} (hg : go s N = some s) (h3 : 3 ≤ N.length)
include hg h3

theorem ok_at {i : ℕ} (hi : i < N.length) : N[i].ok (N[(ofSizes (sizes N)).pr i]'(by
    have : (ofSizes (sizes N)).n = N.length := by simp [ofSizes, sizes]
    unfold Wheel.pr; split_ifs <;> omega)).out = true := by
  obtain ⟨h1, h2⟩ := go_all hg
  have hn : (ofSizes (sizes N)).n = N.length := by simp [ofSizes, sizes]
  have := h1 i hi
  by_cases h0 : i = 0
  · subst h0
    rw [dite_eq_left rfl, h2 (by omega)] at this
    simpa only [Wheel.pr, if_true, hn] using this
  · rw [dite_eq_right h0] at this
    simpa only [Wheel.pr, ite_eq_right h0] using this

end

/-- the coloring `L` of the places has the right tags, and the color `0` at the feet -/
def Fit (P : List (Bool × Bool)) (L : CL) : Prop := Forall₂ (fun p d => d.2 = p.1 ∧ (p.2 = true → d.1 = c0)) P L

theorem sizes_ge {N : List Nb} : ∀ x ∈ sizes N, 5 ≤ x := by
  intro x hx; obtain ⟨a, -, rfl⟩ := mem_map.1 hx; unfold size; split_ifs <;> omega

theorem prp_of_adj : ∀ (z : List Color) (T : List Bool) (x : Color), z.length = T.length →
    (∀ q, q < z.length → (x :: z).getD q 0 ≠ z.getD q 0) → (x :: z).getD z.length 0 ≠ c0 → Prp x (z.zip T)
  | [], _, x, _, _, h => by simpa [Prp] using h
  | y :: z, [], _, h, _, _ => by simp at h
  | y :: z, b :: T, x, hl, h1, h2 => by
    refine ⟨by simpa using h1 0 (by simp), prp_of_adj z T y (by simpa using hl) (fun q hq => ?_) (by simpa using h2)⟩
    have := h1 (q + 1) (by simpa using hq); simpa using this

/-! ### Extension -/

theorem fits_of_urun : ∀ (N : List Nb) (b : Nb) (s : US) (c : Color) (L : CL), s.np = false →
    tgs L = (b.pl.map Prod.fst).tail ++ (places N).map Prod.fst → URun (some s) L → s.f ≠ s.h → s.f ≠ c →
    ∃ q, q ≠ s.f0 ∧ q ≠ s.h ∧ ∀ p, s.f ≠ p → Fits s.h (edges (sizes (b :: N))) p c (L.map Prod.fst ++ [s.k0]) q := by
  intro N
  induction N with
  | nil =>
    intro b s c L hnp ht hr h1 h3
    cases hb : b.hex with
    | false =>
      have : L = [] := by simpa [pl, hb, places, tgs] using ht
      subst this
      have ha : UAccP s := of_decide_eq_true hr
      exact ⟨s.f, ha.2, h1, fun p h2 => ⟨s.f, h1, h2, h3, by simpa [size, hb] using ha.1, by simp [size, hb], by simp [size, hb, Fits]⟩⟩
    | true =>
      obtain _ | ⟨⟨d, t⟩, _ | ⟨e, L⟩⟩ := L
      · simp [pl, hb, places, tgs] at ht
      · obtain rfl : t = true := by simpa [pl, hb, places, tgs] using ht
        obtain ⟨s', hs, ha⟩ := hr
        obtain _ | s' := s'
        · simp [ustepB] at hs
        have hs : UStepP s d true s' := of_decide_eq_true hs
        obtain ⟨a1, a2, a3, a4, a5, -⟩ := hs
        obtain ⟨-, a6, -⟩ := a5 rfl
        have ha : UAccP s' := of_decide_eq_true ha
        rw [UAccP, a3, a4, a6] at ha
        exact ⟨s.f, ha.2, h1, fun p h2 => ⟨s.f, h1, h2, h3, by simpa [size, hb] using ⟨a1, ha.1⟩, by simp [size, hb], by simp [size, hb, Fits]⟩⟩
      · simp [pl, hb, places, tgs] at ht
  | cons b' N ih =>
    -- reading the first place of `b'`
    have step : ∀ (s : US) (L : CL), tgs L = (places (b' :: N)).map Prod.fst → URun (some s) L → ∃ d L' s', L = (d, false) :: L' ∧
        s.f ≠ d ∧ s'.h = s.h ∧ s'.f0 = s.f0 ∧ s'.k0 = s.k0 ∧ s'.np = false ∧ s'.f ≠ s.h ∧ s'.f ≠ s.f ∧ s'.f ≠ d ∧ URun (some s') L' ∧
        tgs L' = (b'.pl.map Prod.fst).tail ++ (places N).map Prod.fst := by
      intro s L ht hr
      have e : (places (b' :: N)).map Prod.fst = false :: ((b'.pl.map Prod.fst).tail ++ (places N).map Prod.fst) := by
        simp only [places, flatMap_cons, map_append, pl]; split_ifs <;> rfl
      rw [e] at ht
      obtain _ | ⟨⟨d, t⟩, L⟩ := L
      · simp [tgs] at ht
      obtain ⟨rfl, ht⟩ : t = false ∧ _ := by simpa [tgs] using ht
      obtain ⟨s', hs, ha⟩ := hr
      obtain _ | s' := s'
      · simp [ustepB] at hs
      have hs : UStepP s d false s' := of_decide_eq_true hs
      obtain ⟨a1, a2, a3, a4, -, a5⟩ := hs
      obtain ⟨b1, b2, b3, b4⟩ := a5 rfl
      exact ⟨d, L, s', rfl, a1, a2, a3, a4, b1, b2, b3, b4, ha, by simpa [tgs] using ht⟩
    intro b s c L hnp ht hr h1 h3
    cases hb : b.hex with
    | false =>
      have ht : tgs L = (places (b' :: N)).map Prod.fst := by simpa [pl, hb] using ht
      obtain ⟨d, L', s', rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := step s L ht hr
      obtain ⟨q, q1, q2, q3⟩ := ih b' s' d L' a5 a10 a9 (by rw [a2]; exact a6) a8
      rw [a3] at q1; rw [a2] at q2 q3; rw [a4] at q3
      refine ⟨q, q1, q2, fun p h2 => ⟨s.f, h1, h2, h3, by simpa [size, hb] using a1, by simp [size, hb], ?_⟩⟩
      have q3 := q3 s.f a7
      simpa [size, hb, edges, sizes] using q3
    | true =>
      obtain _ | ⟨⟨m, t⟩, L⟩ := L
      · simp [pl, hb, tgs] at ht
      obtain ⟨rfl, ht'⟩ : t = true ∧ tgs L = (places (b' :: N)).map Prod.fst := by simpa [pl, hb, tgs] using ht
      obtain ⟨s1, hs, hr⟩ := hr
      obtain _ | s1 := s1
      · simp [ustepB] at hs
      have hs : UStepP s m true s1 := of_decide_eq_true hs
      obtain ⟨c1, c2, c3, c4, c5, -⟩ := hs
      obtain ⟨-, c6, -⟩ := c5 rfl
      obtain ⟨d, L', s', rfl, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := step s1 L ht' hr
      rw [c2] at a2 a6; rw [c3] at a3; rw [c4] at a4; rw [c6] at a1 a7
      obtain ⟨q, q1, q2, q3⟩ := ih b' s' d L' a5 a10 a9 (by rw [a2]; exact a6) a8
      rw [a3] at q1; rw [a2] at q2 q3; rw [a4] at q3
      refine ⟨q, q1, q2, fun p h2 => ⟨s.f, h1, h2, h3, by simpa [size, hb] using ⟨c1, a1⟩, by simp [size, hb], ?_⟩⟩
      have q3 := q3 s.f a7
      simpa [size, hb, edges, sizes] using q3

/-- **Colorings that the wheel automaton reads extend to the wheel.** -/
theorem ext_of_good {b : Nb} {N : List Nb} {z : List Color} (h : Good (((places (b :: N)).map Prod.fst).tail) z) : Ext (sizes (b :: N)) z := by
  obtain ⟨L, rfl, ht, -, s, hs, hr⟩ := h
  obtain _ | s := s
  · simp [ustepB] at hs
  simp only [ustepB, Bool.not_false, Bool.true_and, decide_eq_true_eq] at hs
  obtain ⟨a1, a2, a3, a4, a5⟩ := hs
  have e : ((places (b :: N)).map Prod.fst).tail = (b.pl.map Prod.fst).tail ++ (places N).map Prod.fst := by
    simp only [places, flatMap_cons, map_append, pl]; split_ifs <;> rfl
  obtain ⟨q, q1, q2, q3⟩ := fits_of_urun N b s c0 L a3 (ht.trans e) hr (a2 ▸ a4) (a2 ▸ a5)
  exact ⟨s.h, q, q2, by simpa [a1] using q3 q (a2 ▸ q1.symm)⟩

/-! ### The contraction -/

section
variable {N : List Nb} {s : Bool × Bool} (hg : go s N = some s) (h3 : 3 ≤ N.length)

/-- the neighbor `i` is a leg -/
def Leg (N : List Nb) (i : ℕ) : Prop := ∃ a, N[i]? = some a ∧ a.leg = true
/-- the ring place `q` is a foot -/
def Foot (N : List Nb) (q : ℕ) : Prop := ∃ b, (places N)[q]? = some (b, true)

theorem leg_iff {i : ℕ} (hi : i < N.length) : Leg N i ↔ N[i].leg = true := by
  simp [Leg, getElem?_eq_getElem hi]

theorem n_eq : (ofSizes (sizes N)).n = N.length := by simp [ofSizes, sizes]
theorem r_eq : (ofSizes (sizes N)).r = (places N).length := (places_length N).symm

theorem foot_first {i : ℕ} (hi : i < N.length) : Foot N ((ofSizes (sizes N)).st i) ↔ N[i].f0 = true := by
  have hl : 0 < N[i].pl.length := by unfold pl; split_ifs <;> simp
  have := places_at hi 0 hl
  rw [Nat.add_zero] at this
  rw [Foot, this]
  unfold pl; split_ifs <;> simp

theorem foot_last {i : ℕ} (hi : i < N.length) : Foot N ((ofSizes (sizes N)).st (i + 1) - 1) ↔ N[i].out.2 = true := by
  rw [st_succ hi]
  cases hb : N[i].hex with
  | false =>
    have hl : N[i].pl.length = 1 := by simp [pl, hb]
    rw [hl, Nat.add_sub_cancel, foot_first hi]; simp [out, hb]
  | true =>
    have hl : N[i].pl.length = 2 := by simp [pl, hb]
    have := places_at hi 1 (by omega)
    rw [hl, show (ofSizes (sizes N)).st i + 2 - 1 = (ofSizes (sizes N)).st i + 1 by omega, Foot, this]
    simp [out, pl, hb]

include hg h3

/-- **The contraction**: the hub with the legs, and the feet with the legs that they touch -/
def merge : Wheel.Merge (ofSizes (sizes N)) where
  leg := Leg N
  M i q := Leg N i ∧ Foot N q
  legs i hi h1 h2 := by
    have ok := ok_ofSizes (w := sizes N) (by simpa [sizes] using h3) sizes_ge
    have hs := Wheel.sc_lt ok hi
    have := ok_at hg h3 (n_eq ▸ hs)
    simp only [Wheel.pr_sc ok hi] at this
    rw [n_eq] at hi hs
    rw [leg_iff hi] at h1; rw [leg_iff hs] at h2
    simp [Nb.ok, out, h1, h2] at this
  corner i hi h1 h2 := by
    have ok := ok_ofSizes (w := sizes N) (by simpa [sizes] using h3) sizes_ge
    have hs := Wheel.sc_lt ok hi
    have := ok_at hg h3 (n_eq ▸ hs)
    simp only [Wheel.pr_sc ok hi] at this
    rw [n_eq] at hi hs
    have h1 := h1.1; have h2 := h2.1
    rw [leg_iff hi] at h1; rw [leg_iff hs] at h2
    simp [Nb.ok, out, h1, h2] at this
  side q hq h1 h2 := foot_next hq h1.2 h2.2
  pent i hi _ _ m m' e := by
    have ok := ok_ofSizes (w := sizes N) (by simpa [sizes] using h3) sizes_ge
    have hs := Wheel.sc_lt ok hi
    have m' := m'.2
    rw [← Wheel.wr_st ok hs, e] at m'
    exact foot_next (Wheel.st_lt ok hs) m.2 m'
where
  foot_next {q : ℕ} (hq : q < (ofSizes (sizes N)).r) (h1 : Foot N q) (h2 : Foot N ((ofSizes (sizes N)).wr (q + 1))) : False := by
    have ok := ok_ofSizes (w := sizes N) (by simpa [sizes] using h3) sizes_ge
    obtain ⟨o1, o2, o3⟩ := ok.ow q hq
    obtain ⟨i, hidef⟩ : ∃ i, i = (ofSizes (sizes N)).ow q := ⟨_, rfl⟩
    rw [← hidef] at o1 o2 o3
    have hi : i < N.length := n_eq ▸ o1
    by_cases e : q + 1 = (ofSizes (sizes N)).st (i + 1)
    · have hs := Wheel.sc_lt ok o1
      have := ok_at hg h3 (n_eq ▸ hs)
      simp only [Wheel.pr_sc ok o1] at this
      rw [e, Wheel.wr_st ok o1, foot_first (n_eq ▸ hs)] at h2
      rw [show q = (ofSizes (sizes N)).st (i + 1) - 1 by omega, foot_last hi] at h1
      simp [Nb.ok, h1, h2] at this
    · have := ok_at hg h3 hi
      rw [st_succ hi] at o3 e
      cases hb : N[i].hex with
      | false => simp [pl, hb] at o3 e; omega
      | true =>
        simp only [pl, hb, ite_true, length_cons, length_nil] at o3 e
        obtain rfl : q = (ofSizes (sizes N)).st i := by omega
        have hr := Wheel.st_le ok (show i + 1 ≤ _ from o1)
        rw [st_succ hi] at hr
        simp only [pl, hb, ite_true, length_cons, length_nil] at hr
        rw [Wheel.wr, ite_eq_right (by omega), Foot, places_at hi 1 (by simp [pl, hb])] at h2
        rw [foot_first hi] at h1
        have h2 : N[i].f1 = true := by simpa [pl, hb] using h2
        simp [Nb.ok, hb, h1, h2] at this

/-- **Reducibility from the ring colorings with the color `0` at the feet.** -/
theorem reducible_of_feet (hl : ∃ i, Leg N i)
    (H : ∀ L, Fit (places N) L → (∀ q < L.length, (L.map Prod.fst).getD q 0 ≠ (L.map Prod.fst).getD ((q + 1) % L.length) 0) →
      Leads (Traces (Ext (sizes N))) (trace (L.map Prod.fst))) : FCT.Map.Reducible (ofSizes (sizes N)).conf := by
  have ok := ok_ofSizes (w := sizes N) (by simpa [sizes] using h3) sizes_ge
  have hr := Wheel.r3 ok
  obtain ⟨i0, a0, hi0, hl0⟩ := hl
  have hi0' : i0 < N.length := (_root_.getElem?_eq_some_iff.1 hi0).1
  refine Wheel.reducible ok (merge hg h3) ⟨i0, n_eq ▸ hi0', a0, hi0, hl0⟩ fun Λ hR ψ h4 e1 e2 e3 hΛ => ?_
  generalize hrr : (ofSizes (sizes N)).r = r at *
  have hprop := (hR.proper _ hΛ).2.2
  have adj : ∀ i < r, ψ i ≠ ψ ((i + 1) % r) := by
    intro i hi
    simp only [FCT.Dred.properV, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hprop
    have hj : (i + 1) % r < r := Nat.mod_lt _ (by omega)
    have hji : ((i + 1) % r + r - 1) % r = i := by
      by_cases h : i + 1 = r
      · rw [h, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i + 1 < r), show i + 1 + r - 1 = i + r by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have := hprop _ hj
    rw [hji, FCT.Dred.get_map_range _ hi, FCT.Dred.get_map_range _ hj] at this
    exact Ne.symm this
  -- the feet have the color of the hub
  have hub : ∀ q < r, Foot N q → ψ q = ψ (r + (ofSizes (sizes N)).n) := by
    intro q hq hf
    obtain ⟨o1, o2, o3⟩ := ok.ow q (by omega)
    have e2 := e2 q (by omega)
    obtain ⟨i, hidef⟩ : ∃ i, i = (ofSizes (sizes N)).ow q := ⟨_, rfl⟩
    rw [← hidef] at o1 o2 o3 e2
    have hi : i < N.length := n_eq ▸ o1
    by_cases l : Leg N i
    · rw [e2 ⟨l, hf⟩]; exact e1 _ o1 l
    · have hok := ok_at hg h3 hi
      rw [leg_iff hi, Bool.not_eq_true] at l
      by_cases e : q = (ofSizes (sizes N)).st i
      · have hp := Wheel.pr_lt ok o1
        have hf' := hf
        rw [e, foot_first hi] at hf'
        have lp : Leg N ((ofSizes (sizes N)).pr i) := by
          rw [leg_iff (n_eq ▸ hp)]
          simp only [Nb.ok, out, l, hf', Bool.and_eq_true] at hok
          simpa using hok.1.2
        have := e3 _ hp ⟨lp, by rw [Wheel.sc_pr ok o1, ← e]; exact hf⟩
        rw [Wheel.sc_pr ok o1, ← e] at this
        rw [this]; exact e1 _ hp lp
      · exfalso
        rw [st_succ hi] at o3
        cases hb : N[i].hex with
        | false => simp [pl, hb] at o3; omega
        | true =>
          simp only [pl, hb, ite_true, length_cons, length_nil] at o3
          obtain rfl : q = (ofSizes (sizes N)).st i + 1 := by omega
          rw [Foot, places_at hi 1 (by simp [pl, hb])] at hf
          have hf : N[i].f1 = true := by simpa [pl, hb] using hf
          simp [Nb.ok, hb, l, hf] at hok
  set B := ψ (r + (ofSizes (sizes N)).n)
  have inj : ∀ {x y}, of (ψ x) + of B = of (ψ y) + of B → ψ x = ψ y := fun e => of_inj (h4 _) (h4 _) (add_right_cancel e)
  have hlen : (places N).length = r := by rw [← r_eq, hrr]
  set z := (List.range r).map fun x => of (ψ x) + of B with hz
  have gd : ∀ q < r, z.getD q 0 = of (ψ q) + of B := fun q hq => by
    rw [List.getD_eq_getElem _ _ (by simpa [hz] using hq)]; simp [hz]
  have hzl : z.length = r := by simp [hz]
  have hm : (z.zip ((places N).map Prod.fst)).map Prod.fst = z := map_fst_zip (by simp [hzl, hlen])
  have L := H (z.zip ((places N).map Prod.fst)) (by
      rw [Fit, forall₂_iff_get]
      refine ⟨by simp [hzl, hlen], fun q h1 h2 => ?_⟩
      have hq : q < r := hlen ▸ h1
      simp only [get_eq_getElem, getElem_zip, getElem_map, true_and]
      intro hf
      have := gd q hq
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      rw [this, hub q hq ⟨_, by rw [getElem?_eq_getElem h1, ← hf]⟩]; exact add_self _) (fun q hq => by
      rw [hm]
      rw [show (z.zip ((places N).map Prod.fst)).length = r by simp [hzl, hlen]] at hq ⊢
      rw [gd q hq, gd _ (Nat.mod_lt _ (by omega))]; exact fun e => adj q hq (inj e))
  rw [hm, show z = (((List.range r).map ψ).map of).map (· + of B) by simp [hz], trace_shift] at L
  obtain ⟨l, hl, hΛ'⟩ := exists_word hR (by omega) hΛ L
  exact ⟨_, hΛ', good_of_extends (by simpa [sizes] using h3) sizes_ge hl⟩

end

/-- **Reducibility from the words of the contraction.** The first place is a foot, and has the color `0`. -/
theorem reducible_of_kc {b : Nb} {N : List Nb} {s : Bool × Bool} (hg : go s (b :: N) = some s) (h3 : 3 ≤ (b :: N).length)
    (hl : ∃ i, Leg (b :: N) i) (hf : b.f0 = true) (H : ∀ L, Fit (places (b :: N)) ((c0, false) :: L) → Prp c0 L → KC L) :
    FCT.Map.Reducible (ofSizes (sizes (b :: N))).conf := by
  refine reducible_of_feet hg h3 hl fun L hF hadj => ?_
  obtain ⟨P, hP⟩ : ∃ P, places (b :: N) = (false, true) :: P := by
    simp only [places, flatMap_cons, pl, hf]; split_ifs <;> exact ⟨_, rfl⟩
  have hF' := hF
  rw [Fit, hP, forall₂_cons_left_iff] at hF
  obtain ⟨⟨d, t⟩, L, ⟨rfl, hd⟩, hF, rfl⟩ := hF
  obtain rfl : d = c0 := hd rfl
  have hx : Prp c0 L := by
    have h1 := prp_of_adj (L.map Prod.fst) (L.map Prod.snd) c0 (by simp) (fun q hq => ?_) ?_
    · rwa [← zip_of_prod rfl rfl] at h1
    · have := hadj q (by simp at hq ⊢; omega)
      rw [length_cons, Nat.mod_eq_of_lt (by simp at hq; omega)] at this
      simpa using this
    · have := hadj L.length (by simp)
      rw [length_cons, Nat.mod_self] at this
      simpa using this
  have hk := H L hF' hx
  have ht : tgs L = ((places (b :: N)).map Prod.fst).tail := by
    rw [hP, map_cons, tail_cons]
    clear hP hF' hadj hx hk
    induction hF with
    | nil => rfl
    | cons h _ ih => simp only [tgs, map_cons] at ih ⊢; rw [ih, h.1]
  unfold KC at hk; rw [ht] at hk
  intro Q hQ hq
  obtain ⟨et, ⟨g, l, hG, rfl⟩, hq'⟩ := hk Q hQ hq
  exact ⟨_, ⟨g, l, ext_of_good hG, rfl⟩, hq'⟩

/-- **Reducibility from a class that is won**; `nrm` renames the colors so that the class `K` reads the coloring. -/
theorem reducible_of_auto {b : Nb} {N : List Nb} {s : Bool × Bool} (hg : go s (b :: N) = some s) (h3 : 3 ≤ (b :: N).length)
    (hl : ∃ i, Leg (b :: N) i) (hf : b.f0 = true) {K : Auto} (hK : KL K)
    (nrm : ∀ L, Fit (places (b :: N)) ((c0, false) :: L) → Prp c0 L → ∃ g : Ren, K.Lang (rn g L)) :
    FCT.Map.Reducible (ofSizes (sizes (b :: N))).conf :=
  reducible_of_kc hg h3 hl hf fun L hF hx => by
    obtain ⟨g, hg'⟩ := nrm L hF hx
    exact kc_of_map g (hK _ hg' (prp_rn g hx))

end Bernhart

module

public import FCT.Discharge

@[expose] public section

/-!
# Hubs of degree at least 12

The atlas `bigA` is the standard hub-11 atlas with spokes 9 and 10 read at offsets −2 and −1, so its
positions near spoke 0 name the true neighborhood of a hub of any degree. Outlet certificates and
placement certificates that never use the hub's length are valid at every hub. With them one search
shows that a spoke of a hub of degree ≥ 12 receives at most 5, hence the hub charge is ≤ 60 − 5n ≤ 0.
-/
namespace FCT.Map
open Function FCT.Dred FCT.Cap FCT.LD

variable {D : Type} [DecidableEq D] [Fintype D] {G : Map D}

def bigOff (p : ℕ) : ℤ := if p = 10 then -2 else if p = 11 then -1 else stdOff 11 p
def bigA : Atlas := { par := (List.range 56).map (stdPar 11), poff := (List.range 56).map bigOff }

/-- a rule whose receiver range stops below 12 never sends into a hub of degree ≥ 12 -/
theorem exA12_sound {R : Rule} (h : exA 12 R = true) {w : D} (hn : 12 ≤ minimalPeriod G.f (G.e w)) :
    ¬ ruleFits G R w := by
  simp only [exA, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨_, hpar1⟩, hoff1⟩, c, hcR, hc1, hcn⟩ := h
  intro hR
  have h1 : door G w R.A 1 = G.e w := by
    rw [door_succ G w R.A (by rw [hpar1]; omega), hpar1, hoff1]; simp [door]
  have := hR c hcR
  rw [hc1, letter, h1] at this
  simp [inR, InRange, cap] at hcn this
  omega

/-- validity of one receive entry at big hubs -/
def ValidAb (D : Type) [Finite D] (R : Rule) (oA : Option Cons) : Prop :=
  ∀ (G : Map D), G.Plain → G.Cubic → ∀ w, 12 ≤ minimalPeriod G.f (G.e w) → ruleFits G R w →
    match oA with
    | none => False
    | some O => ∀ o ∈ O, InRange (letter G (G.e w) bigA o.1) o

theorem validAb_none {R : Rule} (h : exA 12 R = true) : ValidAb D R none :=
  fun _ _ _ _ hn hR => exA12_sound h hn hR

def AllValidB (D : Type) [Finite D] : List Rule → List (Option Cons) → Prop
  | [], [] => True
  | R :: rs, t :: ts => ValidAb D R t ∧ AllValidB D rs ts
  | _, _ => False

/-- the receive table as a list of +1 patterns -/
def bigPats : List (Option Cons) → List Pat
  | [] => []
  | none :: ts => bigPats ts
  | some O :: ts => ((1 : ℤ), O) :: bigPats ts

open Classical in
/-- what a dart receives is at most the number of receive patterns that fit at the hub -/
theorem recv_le (hp : G.Plain) (hc : G.Cubic) {y : D} (hn : 12 ≤ minimalPeriod G.f y) :
    ∀ (rs : List Rule) (tb : List (Option Cons)), AllValidB D rs tb →
      (rs.map (fun R => if ruleFits G R (G.e y) then (1 : ℤ) else 0)).sum ≤
        lsum (fun p => letter G y bigA p) (bigPats tb)
  | [], [], _ => by simp [bigPats, lsum]
  | R :: rs, t :: ts, ⟨hR, hrs⟩ => by
    have ih := recv_le hp hc hn rs ts hrs
    have hey : G.e (G.e y) = y := (hp y).1
    have hn' : 12 ≤ minimalPeriod G.f (G.e (G.e y)) := by rw [hey]; exact hn
    rw [List.map_cons, List.sum_cons]
    cases t with
    | none =>
      have : ¬ ruleFits G R (G.e y) := fun h => hR G hp hc _ hn' h
      simp only [this, ite_false, zero_add, bigPats]; exact ih
    | some O =>
      simp only [bigPats, lsum]
      by_cases hf : ruleFits G R (G.e y)
      · have := hR G hp hc _ hn' hf
        rw [hey] at this
        have hfit : Pat.fits ((1 : ℤ), O) (fun p => letter G y bigA p) = true := by
          simp only [Pat.fits, List.all_eq_true, cfits, Bool.and_eq_true, decide_eq_true_eq]
          intro o ho; exact this o ho
        rw [ite_eq_left hf, ite_eq_left hfit]; linarith
      · rw [ite_eq_right hf]
        split_ifs <;> linarith
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

open Classical in
theorem out_le_recv (y : D) (rules : List Rule) :
    out G rules y ≤ (rules.map (fun R => if ruleFits G R (G.e y) then (1 : ℤ) else 0)).sum := by
  unfold out
  have : ∀ k : Fin rules.length, ((if ruleFits G rules[k] (G.e y) then (1 : ℤ) else 0) -
      (if ruleFits G rules[k] y then 1 else 0)) ≤ (if ruleFits G rules[k] (G.e y) then (1 : ℤ) else 0) := by
    intro k; split_ifs <;> norm_num
  refine le_trans (Finset.sum_le_sum (fun k _ => this k)) (le_of_eq ?_)
  exact Fin.sum_univ_fun_getElem rules (fun R => if ruleFits G R (G.e y) then (1 : ℤ) else 0)

/-- `P` never fits the big-hub letters of a Good map -/
def NoFitB (P : Pat) : Prop :=
  ∀ (D : Type) [DecidableEq D] [Finite D] (G : Map D), Good G → ∀ y, P.fits (fun p => letter G y bigA p) = false

/-- **Hubs of degree ≥ 12 have charge ≤ 0.** -/
theorem big_hub {rs : List Rule} {tb : List (Option Cons)} (hv : AllValidB D rs tb)
    (hb : ∀ y : D, 12 ≤ minimalPeriod G.f y → lsum (fun p => letter G y bigA p) (bigPats tb) ≤ 5)
    (hp : G.Plain) (hc : G.Cubic) {z : D} (hn : 12 ≤ minimalPeriod G.f z) :
    hubCharge G (out G rs) z ≤ 0 := by
  unfold hubCharge
  have key : ∀ j ∈ Finset.range (minimalPeriod G.f z), out G rs ((G.f^[j]) z) ≤ 5 := by
    intro j _
    have hj : 12 ≤ minimalPeriod G.f ((G.f^[j]) z) := by rw [per_iter]; exact hn
    exact le_trans (out_le_recv _ _) (le_trans (recv_le hp hc hj _ _ hv) (hb _ hj))
  have := Finset.sum_le_sum key
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have h12 : (12 : ℤ) ≤ minimalPeriod G.f z := by exact_mod_cast hn
  push_cast at this ⊢
  linarith

end FCT.Map

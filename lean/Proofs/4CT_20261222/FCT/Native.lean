module

public import FCT.Assembly
public import FCT.Wheel.Settle
public import FCT.Wheel.HubOK
public import FCT.Near.Outlet
public import FCT.Cap.Rot

@[expose] public section

/-!
# A share rule as a second round

`Scheme.native rules L`: first the rules move charge as usual. Then every country that is still overcharged sends one unit along each
line of `L` that describes it. `native_bound`: if moving charge along `rules ++ L` in one round leaves no overcharge, and every country
that could both share and be shared with has room for everything it could be sent (`Settled`), then the two rounds leave none either.
-/
namespace FCT.Map
open Function Finset FCT.Cap FCT.LD FCT.Wheel FCT.Near

variable {D : Type} {G : Map D}

open Classical in
/-- how many of the rules `L` whose sender passes `p` send a unit out through the dart `y` -/
noncomputable def sent (G : Map D) (p : D → Prop) (L : List Rule) (y : D) : ℤ :=
  (L.map (fun R => if ruleFits G R y ∧ p y then (1 : ℤ) else 0)).sum

theorem sent_nonneg (p : D → Prop) (L : List Rule) (y : D) : 0 ≤ sent G p L y := by
  refine List.sum_nonneg (fun x hx => ?_)
  obtain ⟨R, _, rfl⟩ := List.mem_map.mp hx
  split_ifs <;> norm_num

theorem sent_le {p : D → Prop} (L : List Rule) (y : D) : sent G p L y ≤ sent G (fun _ => True) L y := by
  classical
  refine List.sum_le_sum (fun R _ => ?_)
  by_cases h : ruleFits G R y ∧ p y
  · simp [h.1, h.2]
  · rw [ite_eq_right h]; split_ifs <;> norm_num

theorem sent_pos {p : D → Prop} (L : List Rule) {y : D} (h : p y) : sent G p L y = sent G (fun _ => True) L y := by
  classical
  exact congrArg List.sum (List.map_congr_left fun R _ => by simp [h])

theorem sent_neg {p : D → Prop} (L : List Rule) {y : D} (h : ¬ p y) : sent G p L y = 0 := by
  unfold sent; simp [h]

theorem sent_none {p : D → Prop} {L : List Rule} {y : D} (h : ∀ R ∈ L, ¬ ruleFits G R y) : sent G p L y = 0 := by
  classical
  refine List.sum_eq_zero (fun x hx => ?_)
  obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hx
  rw [ite_eq_right (fun h' => h R hR h'.1)]

theorem out_eq (rules : List Rule) (y : D) : out G rules y = sent G (fun _ => True) rules (G.e y) - sent G (fun _ => True) rules y := by
  classical
  unfold out sent
  rw [Finset.sum_sub_distrib]
  simp only [and_true]
  rw [← Fin.sum_univ_fun_getElem rules (fun R => if ruleFits G R (G.e y) then (1 : ℤ) else 0),
    ← Fin.sum_univ_fun_getElem rules (fun R => if ruleFits G R y then (1 : ℤ) else 0)]
  rfl

theorem sent_append (p : D → Prop) (a b : List Rule) (y : D) : sent G p (a ++ b) y = sent G p a y + sent G p b y := by
  unfold sent; rw [List.map_append, List.sum_append]

/-- first `rules`, then the lines `L`, but only for countries that are still overcharged -/
noncomputable def Scheme.native (rules L : List Rule) : Scheme where
  flow := fun G y =>
    let p := fun y => 0 < hubCharge G (out G rules) y
    out G rules y + (sent G p L (G.e y) - sent G p L y)
  sum_nonneg := fun G _ => by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [sum_out, Equiv.sum_comp G.e (fun y => sent G _ L y)]; simp

/-- at a country of degree `n` that some line of `L` describes, there is room for all units that `L` could bring -/
def Settled (n : ℕ) (rules L : List Rule) : Prop :=
  ∀ (D : Type) [DecidableEq D] [Fintype D] (G : Map D), Good G → ∀ z, minimalPeriod G.f z = n → ∀ j < n, ∀ R ∈ L, ruleFits G R ((G.f^[j]) z) →
    (∀ i < n, ∀ R ∈ L, ¬ ruleFits G R (G.e ((G.f^[i]) z))) ∨
    hubCharge G (out G rules) z + ∑ i ∈ range n, sent G (fun _ => True) L (G.e ((G.f^[i]) z)) ≤ 0

theorem hubCharge_iter [Fintype D] (o : D → ℤ) (z : D) (j : ℕ) : hubCharge G o ((G.f^[j]) z) = hubCharge G o z := by
  classical
  unfold hubCharge
  rw [per_iter]
  congr 1
  have hn := per_pos G.f z
  rw [← sum_rot hn j (fun r => o ((G.f^[r]) z))]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_mod_minimalPeriod_eq, ← iterate_add_apply, Nat.add_comm]

theorem native_bound {n : ℕ} {rules L : List Rule} (h : (Scheme.ofRules (rules ++ L)).Bound (· = n)) (hs : Settled n rules L) :
    (Scheme.native rules L).Bound (· = n) := by
  intro D _ _ G hG z hn
  have h1 := h D G hG z hn
  have hs := hs D G hG z hn
  set p := fun y => 0 < hubCharge G (out G rules) y with hp
  set y := fun i => (G.f^[i]) z
  have hpy : ∀ i, p (y i) ↔ p z := fun i => by simp only [hp]; rw [hubCharge_iter]
  have e1 : hubCharge G ((Scheme.ofRules (rules ++ L)).flow G) z = hubCharge G (out G rules) z +
      ∑ i ∈ range n, sent G (fun _ => True) L (G.e (y i)) - ∑ i ∈ range n, sent G (fun _ => True) L (y i) := by
    show hubCharge G (out G (rules ++ L)) z = _
    unfold hubCharge
    rw [hn, add_sub_assoc, add_assoc, ← sum_sub_distrib, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [out_eq, sent_append]; ring
  have e2 : hubCharge G ((Scheme.native rules L).flow G) z = hubCharge G (out G rules) z +
      ∑ i ∈ range n, sent G p L (G.e (y i)) - ∑ i ∈ range n, sent G p L (y i) := by
    show hubCharge G (fun y => out G rules y + (sent G p L (G.e y) - sent G p L y)) z = _
    unfold hubCharge
    rw [hn, add_sub_assoc, add_assoc, ← sum_sub_distrib, ← sum_add_distrib]
  rw [e1] at h1
  rw [e2]
  have hin : ∑ i ∈ range n, sent G p L (G.e (y i)) ≤ ∑ i ∈ range n, sent G (fun _ => True) L (G.e (y i)) :=
    sum_le_sum fun i _ => sent_le L _
  by_cases hz : p z
  · rw [sum_congr rfl (fun i _ => sent_pos L ((hpy i).mpr hz)) (g := fun i => sent G (fun _ => True) L (y i))]
    linarith
  · rw [sum_eq_zero (f := fun i => sent G p L (y i)) (fun i _ => sent_neg L (fun h => hz ((hpy i).mp h))), sub_zero]
    have hz' : hubCharge G (out G rules) z ≤ 0 := not_lt.mp hz
    by_cases hf : ∃ j < n, ∃ R ∈ L, ruleFits G R (y j)
    · obtain ⟨j, hj, R, hR, hf⟩ := hf
      rcases hs j hj R hR hf with h0 | h0
      · rw [sum_eq_zero (f := fun i => sent G p L (G.e (y i))) (fun i hi => sent_none (h0 i (mem_range.mp hi)))]; simpa using hz'
      · linarith
    · push Not at hf
      rw [sum_eq_zero (f := fun i => sent G (fun _ => True) L (y i)) (fun i hi => sent_none (hf i (mem_range.mp hi)))] at h1
      linarith

/-- no line is about countries of degree `n` -/
theorem Settled.of_none {n : ℕ} {rules L : List Rule} (h : L.all (fun R => R.cons.any (fun c => Nat.beq c.1 0 && !inR (cap n) c)) = true) :
    Settled n rules L := by
  intro D _ _ G _ z hz j _ R hR hf
  exfalso
  obtain ⟨c, hc, h1⟩ := List.any_eq_true.mp (List.all_eq_true.mp h R hR)
  rw [Bool.and_eq_true, Nat.beq_eq] at h1
  have h2 := hf c hc
  simp only [letter, door, h1.1, per_iter, hz] at h2
  simp [inR, h2.1, h2.2] at h1

/-- the bound for a whole range of degrees -/
theorem native_bound_of {P : ℕ → Prop} {rules L : List Rule} (h : (Scheme.ofRules (rules ++ L)).Bound P) (hs : ∀ n, P n → Settled n rules L) :
    (Scheme.native rules L).Bound P := fun D _ _ G hG z hz =>
  native_bound (n := minimalPeriod G.f z) (fun D' _ _ G' hG' z' hz' => h D' G' hG' z' (by rw [hz']; exact hz)) (hs _ hz) D G hG z rfl
end FCT.Map

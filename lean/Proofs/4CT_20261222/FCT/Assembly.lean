module

public import FCT.Discharge
public import FCT.Expand
public import FCT.Big

@[expose] public section

/-! Final assembly. A *discharging scheme* moves charge across darts without losing any in total.
If some scheme leaves no face of a minimal counterexample with positive charge, every map is
four-colorable. A list of rules is a scheme (`Scheme.ofRules`), and schemes add, so a rule list can be
extended by further transfers. -/
namespace FCT.Map
open Function FCT.Cap FCT.LD

/-- A way of moving charge: `flow G y` is what the face of `y` receives through the dart `y`.
In a Good map no charge is lost in total. -/
structure Scheme where
  flow : {D : Type} → [Finite D] → Map D → D → ℤ
  sum_nonneg : ∀ {D : Type} [Fintype D] (G : Map D), Good G → 0 ≤ ∑ y, flow G y

/-- a list of rules is a scheme: every unit sent is received -/
noncomputable def Scheme.ofRules (rs : List Rule) : Scheme where
  flow := fun G y => out G rs y
  sum_nonneg := fun G _ => (sum_out (G := G) rs).ge

/-- two schemes used together -/
instance : Add Scheme where
  add S T :=
    { flow := fun G y => S.flow G y + T.flow G y
      sum_nonneg := fun G hG => by
        rw [Finset.sum_add_distrib]; exact add_nonneg (S.sum_nonneg G hG) (T.sum_nonneg G hG) }

/-- every face of a Good map whose degree satisfies `P` ends with charge at most zero -/
def Scheme.Bound (S : Scheme) (P : ℕ → Prop) : Prop :=
  ∀ (D : Type) [DecidableEq D] [Fintype D] (G : Map D), Good G → ∀ z, P (minimalPeriod G.f z) →
    hubCharge G (S.flow G) z ≤ 0

/-- a valid outlet table plus a word bound gives the bound at one hub degree -/
theorem hubBound_of {rs : List Rule} {n : ℕ} {tab : List (Option Cons × Option Cons)}
    (hv : ∀ (D : Type) [Finite D], AllValid D n rs tab) (hpos : posOK n tab = true)
    (hn0 : 0 < n) (h12 : n ≤ 12)
    (hw : ∀ (D : Type) [DecidableEq D] [Fintype D] (G : Map D), Good G → ∀ z,
      minimalPeriod G.f z = n → Letters n (fun p => letter G z (stdA n) p) →
      wordCharge n tab (fun p => letter G z (stdA n) p) ≤ 0) : (Scheme.ofRules rs).Bound (· = n) := by
  intro D _ _ G hG z hn
  exact hub_le_zero (hv D) hpos hG hn hn0 (hw D G hG z hn (letters_good hG hn h12))

/-- no Good map exists once the scheme bounds every face -/
theorem Scheme.noGood (S : Scheme) (hb : S.Bound (5 ≤ ·))
    {D : Type} [DecidableEq D] [Fintype D] (G : Map D) (hG : Good G) : False := by
  rcases isEmpty_or_nonempty D with hD | hD
  · exact hG.hnc ⟨fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  obtain ⟨z, hz⟩ := exists_pos G hG.hP hG.hp hG.hc hG.hn (S.flow G) (S.sum_nonneg G hG)
  exact absurd (hb D G hG z (face_ge5 hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc z)) (not_le.2 hz)

/-- **The four color theorem** from any scheme that bounds every face of degree at least 5. -/
theorem Scheme.fourColor (S : Scheme) (hb : S.Bound (5 ≤ ·)) : FourColorStatement :=
  fourColor_of_noGood (fun D _ _ G hP hp hb' hc hn hmin hnc => by
    have := Fintype.ofFinite D
    exact S.noGood hb G ⟨hP, hp, hb', hc, hn, hmin, hnc⟩)

/-- the usual split: one bound for each degree 5 to 11 and one for all larger degrees -/
theorem Scheme.fourColor_of_bounds (S : Scheme) (hb : ∀ n, 5 ≤ n → n ≤ 11 → S.Bound (· = n))
    (hbig : S.Bound (12 ≤ ·)) : FourColorStatement :=
  S.fourColor (fun D _ _ G hG z h5 => by
    by_cases h12 : 12 ≤ minimalPeriod G.f z
    · exact hbig D G hG z h12
    · exact hb _ h5 (by omega) D G hG z rfl)

/-- the same, with the seven degrees written out -/
theorem Scheme.fourColor_of_hubs (S : Scheme) (h5 : S.Bound (· = 5)) (h6 : S.Bound (· = 6)) (h7 : S.Bound (· = 7)) (h8 : S.Bound (· = 8))
    (h9 : S.Bound (· = 9)) (h10 : S.Bound (· = 10)) (h11 : S.Bound (· = 11)) (hbig : S.Bound (12 ≤ ·)) : FourColorStatement :=
  S.fourColor_of_bounds (fun n h h' => by interval_cases n <;> assumption) hbig

/-- control: the scheme that moves nothing does not bound a face of degree 5 -/
theorem ofRules_nil_not_bound {D : Type} [Fintype D] (G : Map D) {z : D}
    (hz : minimalPeriod G.f z = 5) : 0 < hubCharge G ((Scheme.ofRules []).flow G) z := by
  simp [hubCharge, Scheme.ofRules, out, hz]
end FCT.Map

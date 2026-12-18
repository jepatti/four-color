import FourColorGeometry.PG.PGSpider

/-! # Pentagon wheel with one gap: the spider contract is a legal reducer (no exemptions)

The spider is a star of stars (hub – legs – feet); legs are pairwise non-adjacent and each foot
belongs to one leg.  So a lifted path has at most four darts with the hub in the middle, and
the apex of a four-dart path would be a face touching two feet: impossible. -/

namespace FourColor
namespace PG

open _root_.List

macro "s_split" h:ident : tactic =>
  `(tactic| (rcases $h:ident with
      (⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, ⟨_, _, _⟩ | _⟩) |
      (⟨_, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, ⟨_, _, _⟩ | _⟩)))

variable {j : ℕ}

theorem s_irrefl {x : ℕ} (h : S j x x) : False := by
  unfold S SE at h; s_split h
  all_goals first | omega | (rename_i hw; unfold WA at hw; omega)

theorem s_ring_ring {x y : ℕ} (hx : x < j + 4) (hy : y < j + 4) (h : S j x y) :
    x = y + 1 ∨ y = x + 1 ∨ (x = 0 ∧ y = j + 3) ∨ (y = 0 ∧ x = j + 3) := by
  unfold S SE at h; s_split h <;> omega

theorem s_wheel_wheel {i i' : ℕ} (hi : i < j + 2) (hi' : i' < j + 2) (h : S j (j + 4 + i) (j + 4 + i')) :
    i = i' + 1 ∨ i' = i + 1 := by
  unfold S SE at h; s_split h
  all_goals first | omega | (rename_i hw; unfold WA at hw; omega)

theorem s_hub_ring {x : ℕ} (hx : x < j + 4) (h : S j (j + 4 + (j + 2)) x) : x = 2 := by
  unfold S SE at h; s_split h
  all_goals first | omega | (rename_i hw; unfold WA at hw; omega)

theorem s_hub_iff {c : ℕ} (h : S j c (j + 4 + (j + 2))) : (j + 4 ≤ c ∧ c < j + 4 + (j + 2)) ∨ c = 2 := by
  unfold S SE at h; s_split h
  all_goals first | omega | (rename_i hw; unfold WA at hw; omega)

theorem s_wheel_ring {i x : ℕ} (hi : i < j + 2) (hx : x < j + 4) (h : S j (j + 4 + i) x) : WA j i x := by
  unfold S SE at h
  rcases h with (⟨_, _, _⟩ | ⟨i', hi', hy, hw⟩ | ⟨_, _, _, _⟩ | ⟨_, ⟨_, _, _⟩ | _⟩) |
      (⟨_, _, _⟩ | ⟨i', hi', hy, hw⟩ | ⟨_, _, _, _⟩ | ⟨_, ⟨_, _, _⟩ | _⟩)
  all_goals first | omega | (unfold WA at hw; omega) | (rw [show i = i' by omega]; exact hw)

/-! ### Spider structure -/

def IsLeg (j v : ℕ) : Prop := j + 4 ≤ v ∧ v < j + 4 + (j + 2) ∧ (v - (j + 4)) % 2 = 0

/-- the other end of a spider edge at a leg -/
def LegNb (j v y : ℕ) : Prop := y = j + 4 + (j + 2) ∨ (y < j + 4 ∧ y = ft j (v - (j + 4)))

theorem sp_struct {x y : ℕ} (h : SpS j x y) : (IsLeg j x ∧ LegNb j x y) ∨ (IsLeg j y ∧ LegNb j y x) := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr ⟨⟨h1, h2, h3⟩, h4⟩
  · exact Or.inl ⟨⟨h1, h2, h3⟩, h4⟩

theorem ft_ge (i : ℕ) (hi : i < j + 2) : 1 ≤ ft j i ∧ ft j i ≠ 2 ∧ (ft j i = 1 ∨ 4 ≤ ft j i) := by
  unfold ft; split_ifs <;> omega

theorem ft_cases (i : ℕ) : (i = 0 ∧ ft j i = 1) ∨ (1 ≤ i ∧ ft j i = j + 5 - i) := by
  unfold ft; split_ifs <;> omega

theorem wa_nz {i x : ℕ} (h : WA j i x) (hx : x ≠ 0) :
    (i = 0 ∧ x ≤ 2) ∨ (1 ≤ i ∧ (x = j + 5 - i ∨ x = j + 4 - i)) ∨ (i = j + 1 ∧ x = 2) := by
  unfold WA MW.xe at h; rw [if_neg hx] at h; omega

theorem not_leg_nb {v y : ℕ} (hv : IsLeg j v) (h : LegNb j v y) : ¬ IsLeg j y := by
  unfold IsLeg at hv ⊢; unfold LegNb at h; omega

theorem leg_or {x y : ℕ} (h : SpS j x y) : IsLeg j x ∨ IsLeg j y := by
  rcases sp_struct h with ⟨hx, -⟩ | ⟨hy, -⟩
  · exact Or.inl hx
  · exact Or.inr hy

theorem not_both {x y : ℕ} (h : SpS j x y) : ¬ (IsLeg j x ∧ IsLeg j y) := by
  rintro ⟨hx, hy⟩
  rcases sp_struct h with ⟨hx', h'⟩ | ⟨hy', h'⟩
  · exact not_leg_nb hx' h' hy
  · exact not_leg_nb hy' h' hx

/-- each foot belongs to one leg -/
theorem foot_one_leg {a c b : ℕ} (ha : IsLeg j a) (hc : IsLeg j c) (hb : b < j + 4)
    (h1 : b = ft j (a - (j + 4))) (h2 : b = ft j (c - (j + 4))) : a = c := by
  unfold IsLeg at ha hc; unfold ft at h1 h2; split_ifs at h1 h2 <;> omega

theorem sp_mid_hub {a b c : ℕ} (h1 : SpS j a b) (h2 : SpS j b c) (hac : a ≠ c) (hb : ¬ IsLeg j b) :
    b = j + 4 + (j + 2) := by
  rcases sp_struct h1 with ⟨ha, hb'⟩ | ⟨hb', -⟩
  · rcases sp_struct h2 with ⟨hb'', -⟩ | ⟨hc, hb''⟩
    · exact absurd hb'' hb
    · rcases hb' with h | ⟨hbR, e1⟩
      · exact h
      · rcases hb'' with h | ⟨-, e2⟩
        · exact h
        · exact absurd (foot_one_leg ha hc hbR e1 e2) hac
  · exact absurd hb' hb

theorem legs_apart {a c : ℕ} (ha : IsLeg j a) (hc : IsLeg j c) (h : S j c a) : False := by
  obtain ⟨i, rfl⟩ : ∃ i, a = j + 4 + i := ⟨a - (j + 4), by unfold IsLeg at ha; omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, c = j + 4 + k := ⟨c - (j + 4), by unfold IsLeg at hc; omega⟩
  unfold IsLeg at ha hc
  have := s_wheel_wheel (j := j) (by omega) (by omega) h
  simp only [Nat.add_sub_cancel_left] at ha hc
  omega

theorem sp_no_path5 {f1 f2 f3 f4 f5 f6 : ℕ} (h1 : SpS j f1 f2) (h2 : SpS j f2 f3)
    (h3 : SpS j f3 f4) (h4 : SpS j f4 f5) (h5 : SpS j f5 f6)
    (hnd : [f1, f2, f3, f4, f5, f6].Nodup) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  by_cases hl2 : IsLeg j f2
  · have n3 : ¬ IsLeg j f3 := fun h => not_both h2 ⟨hl2, h⟩
    have l4 := (leg_or h3).resolve_left n3
    have n5 : ¬ IsLeg j f5 := fun h => not_both h4 ⟨l4, h⟩
    have e3 := sp_mid_hub h2 h3 (by tauto) n3
    have e5 := sp_mid_hub h4 h5 (by tauto) n5
    exact hnd.2.2.1.2.1 (e3.trans e5.symm)
  · have e2 := sp_mid_hub h1 h2 (by tauto) hl2
    have l3 := (leg_or h2).resolve_left hl2
    have n4 : ¬ IsLeg j f4 := fun h => not_both h3 ⟨l3, h⟩
    have e4 := sp_mid_hub h3 h4 (by tauto) n4
    exact hnd.2.1.2.1 (e2.trans e4.symm)

/-- the end of a two-edge spider path through the hub, other than the hub, is a foot -/
theorem end_foot {f1 f2 : ℕ} (h : SpS j f1 f2) (hl : IsLeg j f2) (hne : f1 ≠ j + 4 + (j + 2)) :
    f1 < j + 4 ∧ f1 = ft j (f2 - (j + 4)) := by
  rcases sp_struct h with ⟨hl1, -⟩ | ⟨-, hn⟩
  · exact absurd ⟨hl1, hl⟩ (not_both h)
  · rcases hn with e | e
    · exact absurd e hne
    · exact e

theorem sp_no_apex {f1 f2 f3 f4 f5 c : ℕ}
    (h1 : SpS j f1 f2) (h2 : SpS j f2 f3) (h3 : SpS j f3 f4) (h4 : SpS j f4 f5) (hnd : [f1, f2, f3, f4, f5].Nodup)
    (a1 : S j c f1) (a3 : S j c f3) (a5 : S j c f5) : False := by
  simp only [nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at hnd
  by_cases hl2 : IsLeg j f2
  · have n3 : ¬ IsLeg j f3 := fun h => not_both h2 ⟨hl2, h⟩
    have l4 := (leg_or h3).resolve_left n3
    have e3 := sp_mid_hub h2 h3 (by tauto) n3
    have n13 := hnd.1.2.1
    have n35 := hnd.2.2.1.2
    have n15 := hnd.1.2.2.2
    subst e3
    obtain ⟨r1, q1⟩ := end_foot h1 hl2 n13
    obtain ⟨r5, q5⟩ := end_foot (Or.symm h4) l4 (Ne.symm n35)
    have g1 := ft_ge (j := j) (f2 - (j + 4)) (by unfold IsLeg at hl2; omega)
    have g5 := ft_ge (j := j) (f4 - (j + 4)) (by unfold IsLeg at l4; omega)
    unfold IsLeg at hl2 l4
    rcases s_hub_iff a3 with ⟨hc1, hc2⟩ | rfl
    · obtain ⟨i, rfl⟩ : ∃ i, c = j + 4 + i := ⟨c - (j + 4), by omega⟩
      have w1 := s_wheel_ring (by omega) r1 a1
      have w5 := s_wheel_ring (by omega) r5 a5
      have k1 := ft_cases (j := j) (f2 - (j + 4)); have k5 := ft_cases (j := j) (f4 - (j + 4))
      rw [← q1] at k1; rw [← q5] at k5
      have v1 := wa_nz w1 (by omega); have v5 := wa_nz w5 (by omega)
      clear w1 w5 q1 q5 a1 a3 a5 h1 h2 h3 h4 g1 g5
      rcases k1 with ⟨k1, k1'⟩ | ⟨k1, k1'⟩ <;> rcases k5 with ⟨k5, k5'⟩ | ⟨k5, k5'⟩ <;>
        rcases v1 with v1 | v1 | v1 <;> rcases v5 with v5 | v5 | v5 <;> omega
    · have := s_ring_ring (by omega) r1 a1
      have := s_ring_ring (by omega) r5 a5
      have k1 := ft_cases (j := j) (f2 - (j + 4)); have k5 := ft_cases (j := j) (f4 - (j + 4))
      rw [← q1] at k1; rw [← q5] at k5
      omega
  · have e2 := sp_mid_hub h1 h2 (by tauto) hl2
    have l3 := (leg_or h2).resolve_left hl2
    have n4 : ¬ IsLeg j f4 := fun h => not_both h3 ⟨l3, h⟩
    have e4 := sp_mid_hub h3 h4 (by tauto) n4
    exact hnd.2.1.2.1 (e2.trans e4.symm)

theorem sp_no_tri {a b c : ℕ} (h1 : SpS j a b) (h2 : SpS j b c) (h3 : S j c a) : False := by
  by_cases hb : IsLeg j b
  · have na : ¬ IsLeg j a := fun h => not_both h1 ⟨h, hb⟩
    have nc : ¬ IsLeg j c := fun h => not_both h2 ⟨hb, h⟩
    have ea : LegNb j b a := by
      rcases sp_struct h1 with ⟨hl, -⟩ | ⟨-, ha⟩
      · exact absurd hl na
      · exact ha
    have ec : LegNb j b c := by
      rcases sp_struct h2 with ⟨-, hc⟩ | ⟨hl, -⟩
      · exact hc
      · exact absurd hl nc
    have g := ft_ge (j := j) (b - (j + 4)) (by unfold IsLeg at hb; omega)
    rcases ea with rfl | ⟨ar, ae⟩ <;> rcases ec with rfl | ⟨cr, ce⟩
    · exact s_irrefl h3
    · have := s_hub_ring cr (s_symm h3); omega
    · have := s_hub_ring ar h3; omega
    · rw [← ce] at ae; subst ae; exact s_irrefl h3
  · have la := (leg_or h1).resolve_right hb
    have lc := (leg_or h2).resolve_left hb
    exact legs_apart la lc h3

end PG
end FourColor

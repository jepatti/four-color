module

public import Lemmas.Light
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# The dodecahedron

The dodecahedron as a map with 60 darts. It meets every hypothesis of the theorems in `Lemmas.Light`, so these are not empty, and
two stronger claims fail on it: no pentagon touches a hexagon (`no_five_six`), and no three faces at a vertex have 14 sides or fewer
in all (`no_light14`).
-/

namespace Light.Dodeca

open Equiv Function FCT FCT.Map

set_option maxRecDepth 100000

def eV : Fin 60 → Fin 60 := ![1, 0, 6, 8, 10, 12, 2, 15, 3, 18, 4, 21, 5, 24, 19, 7, 28, 30, 9, 14, 25, 11, 34, 29, 13, 20, 36, 38, 16, 23, 17, 40, 42,
    44, 22, 46, 26, 49, 27, 50, 31, 48, 32, 54, 33, 55, 35, 53, 41, 37, 39, 57, 56, 47, 43, 45, 52, 51, 59, 58]
def nV : Fin 60 → Fin 60 := ![2, 4, 5, 1, 3, 0, 14, 6, 17, 8, 20, 10, 23, 12, 7, 27, 15, 9, 26, 18, 11, 33, 21, 13, 32, 24, 19, 16, 35, 28, 34, 30, 25,
    22, 31, 29, 48, 36, 49, 38, 52, 40, 53, 42, 54, 44, 57, 46, 37, 39, 58, 50, 41, 43, 45, 59, 55, 47, 51, 56]
def nI : Fin 60 → Fin 60 := ![5, 3, 0, 4, 1, 2, 7, 14, 9, 17, 11, 20, 13, 23, 6, 16, 27, 8, 19, 26, 10, 22, 33, 12, 25, 32, 18, 15, 29, 35, 31, 34, 24,
    21, 30, 28, 37, 48, 39, 49, 41, 52, 43, 53, 45, 54, 47, 57, 36, 38, 51, 58, 40, 42, 44, 56, 59, 46, 50, 55]
def fV : Fin 60 → Fin 60 := ![3, 5, 7, 9, 11, 13, 0, 16, 4, 19, 1, 22, 2, 25, 26, 14, 29, 31, 17, 6, 32, 20, 30, 35, 23, 10, 37, 39, 27, 12, 8, 41, 43,
    45, 33, 47, 18, 38, 15, 51, 34, 36, 24, 44, 21, 56, 28, 42, 52, 48, 49, 46, 59, 57, 53, 54, 40, 58, 55, 50]
def fI : Fin 60 → Fin 60 := ![6, 10, 12, 0, 8, 1, 19, 2, 30, 3, 25, 4, 29, 5, 15, 38, 7, 18, 36, 9, 21, 44, 11, 24, 42, 13, 14, 28, 46, 16, 22, 17, 20,
    34, 40, 23, 41, 26, 37, 27, 56, 31, 47, 32, 43, 33, 51, 35, 49, 50, 59, 39, 48, 54, 55, 58, 45, 53, 57, 52]

/-- a smaller dart one link away -/
def par : Fin 60 → Fin 60 := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 7, 8, 9, 9, 10, 11, 11, 12, 13, 13, 14, 15, 16, 16, 17, 17, 20, 21, 22, 23,
    26, 26, 27, 27, 31, 31, 32, 32, 33, 33, 35, 35, 36, 37, 39, 39, 40, 42, 43, 45, 45, 46, 50, 52]

def map : Map (Fin 60) where
  e := ⟨eV, eV, by decide, by decide⟩
  n := ⟨nV, nI, by decide, by decide⟩
  f := ⟨fV, fI, by decide, by decide⟩
  nfe := by decide

theorem plain : map.Plain := by unfold Map.Plain; decide

theorem cubic : map.Cubic := by unfold Map.Cubic; decide

theorem size_eq (x : Fin 60) : map.faceSize x = 5 :=
  per_prime map.f x (by decide) (by revert x; decide) (by revert x; decide)

theorem reach (x : Fin 60) : Relation.EqvGen map.Link 0 x := by
  have h : ∀ x : Fin 60, x ≠ 0 → par x < x ∧ map.Link (par x) x := by unfold Map.Link; decide
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    by_cases h0 : x = 0
    · subst h0; exact .refl _
    · exact .trans _ _ _ (ih _ (h x h0).1) (.rel _ _ (h x h0).2)

theorem components : map.components = 1 := by
  rw [Map.components, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ 0⟩⟩
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  exact Quotient.sound (.trans _ _ _ (.symm _ _ (reach _)) (reach _))

theorem planar : map.Planar := by
  have hE := orbits_const map.e (k := 2) (by norm_num) fun y =>
    per_prime map.e y Nat.prime_two (by revert y; decide) (by revert y; decide)
  have hN := orbits_const map.n (k := 3) (by norm_num) fun y =>
    per_prime map.n y Nat.prime_three (by revert y; decide) (by revert y; decide)
  have hF := orbits_const map.f (k := 5) (by norm_num) size_eq
  rw [Fintype.card_fin] at hE hN hF
  rw [Map.Planar, components, Nat.card_eq_fintype_card, Fintype.card_fin]
  have : ((60 + 2 * 1 : ℕ) : ℚ) = ((orbits map.e + orbits map.n + orbits map.f : ℕ) : ℚ) := by
    push_cast; rw [hE, hN, hF]; norm_num
  exact_mod_cast this

/-- the dodecahedron meets the hypotheses -/
theorem ok : CubicMap map ∧ ∀ x, 5 ≤ map.faceSize x :=
  ⟨⟨planar, plain, cubic, by decide⟩, fun x => (size_eq x).ge⟩

theorem no_five_six : ¬ ∃ x, map.faceSize x = 5 ∧ map.faceSize (map.e x) = 6 := by
  rintro ⟨x, -, h⟩
  rw [size_eq] at h
  omega

theorem no_light14 : ¬ ∃ x, map.faceSize x + map.faceSize (map.e x) + map.faceSize (map.e (map.f x)) ≤ 14 := by
  rintro ⟨x, h⟩
  simp only [size_eq] at h
  omega

theorem light_triangle_instance : ∃ x, map.faceSize x + map.faceSize (map.e x) + map.faceSize (map.e (map.f x)) ≤ 18 :=
  light_triangle ok.1 ok.2

end Light.Dodeca

module

public import FCT.LD.Build
public import FCT.WordCharge
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Cap lemmas: a kernel-checked bound on the outlet sum of one rotation, from the layered search.
Extra patterns of value 0 (configurations, spoke-class exclusions) are hypotheses "does not fit". -/
namespace FCT.Cap
open FCT.LD FCT.Map

/-- the value of a pattern list on a word: sum of the values of the patterns that fit -/
def lsum (w : ℕ → ℕ) : List Pat → ℤ
  | [] => 0
  | P :: ps => (if P.fits w = true then P.1 else 0) + lsum w ps

theorem lsum_append (w : ℕ → ℕ) (ps qs : List Pat) : lsum w (ps ++ qs) = lsum w ps + lsum w qs := by
  induction ps with
  | nil => simp [lsum]
  | cons P ps ih => simp only [List.cons_append, lsum, ih]; ring

/-- the outlet patterns of a table: receivers `+1`, senders `-1` -/
def tabPats : List (Option Cons × Option Cons) → List Pat
  | [] => []
  | t :: ts => (match t.1 with | none => [] | some O => [((1 : ℤ), O)]) ++
      (match t.2 with | none => [] | some O => [((-1 : ℤ), O)]) ++ tabPats ts

theorem patB_fits (O : Cons) (v : ℤ) (w : ℕ → ℕ) : patB O w = Pat.fits (v, O) w := rfl

theorem tabPats_val : ∀ (tab : List (Option Cons × Option Cons)), ∀ P ∈ tabPats tab, P.1 = 1 ∨ P.1 = -1
  | [], P, hP => by simp [tabPats] at hP
  | ⟨a, b⟩ :: ts, P, hP => by
    simp only [tabPats, List.mem_append] at hP
    rcases hP with (hP | hP) | hP
    · rcases a with _ | A <;> simp at hP; rw [hP]; simp
    · rcases b with _ | B <;> simp at hP; rw [hP]; simp
    · exact tabPats_val ts P hP

theorem tab_sum (w : ℕ → ℕ) : ∀ tab : List (Option Cons × Option Cons),
    ∑ k : Fin tab.length, (optB tab[k].1 w - optB tab[k].2 w) = lsum w (tabPats tab)
  | [] => by simp [tabPats, lsum]
  | t :: ts => by
    show ∑ k : Fin (ts.length + 1), (optB ((t :: ts)[k.1]'(by simp; omega)).1 w -
      optB ((t :: ts)[k.1]'(by simp; omega)).2 w) = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    have ih := tab_sum w ts
    simp only [Fin.getElem_fin] at ih ⊢
    rw [ih, tabPats, lsum_append, lsum_append]
    rcases t with ⟨a, b⟩
    rcases a with _ | A <;> rcases b with _ | B <;>
      simp only [optB, lsum, ← patB_fits] <;>
      (try split_ifs) <;> simp_all <;> ring

end FCT.Cap

namespace FCT.Cap
open FCT.LD FCT.Map
theorem word_eq (n : ℕ) (tab : List (Option Cons × Option Cons)) (w : ℕ → ℕ) :
    wordCharge n tab w = 10 * (6 - (n : ℤ)) + ∑ j ∈ Finset.range n, lsum (fun p => w (rotP n j p)) (tabPats tab) := by
  unfold wordCharge
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← tab_sum]
end FCT.Cap

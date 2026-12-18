import FourColor.Bulk.Reducible
/-! Small generic lemmas that let a bulk certificate be checked in many short kernel steps:
`bulkFinal` as a chain of folds over pieces of the program, and `minPerm` as six fold steps. -/

namespace FourColor
namespace Bulk

theorem bulkFold_append (a b : CProg) (st : ℕ × List ℕ × ℕ) :
    bulkFold (a ++ b) st = bulkFold b (bulkFold a st) := by
  induction a generalizing st with
  | nil => rfl
  | cons s a ih => exact ih _

theorem bulkFold_chain {a b : CProg} {s0 s1 s2 : ℕ × List ℕ × ℕ}
    (h1 : bulkFold a s0 = s1) (h2 : bulkFold b s1 = s2) : bulkFold (a ++ b) s0 = s2 := by
  rw [bulkFold_append, h1, h2]

theorem bulkFinalState_Y (rp : CProg) :
    bulkFinalState (.Y :: rp) = bulkFold rp (2 ^ 21, [0, 1, 2], 3) := rfl

theorem bulkFinal_of_state {cp : CProg} {M : ℕ} {o : List ℕ} {S B : ℕ}
    (h : bulkFinalState cp.reverse = (M, o, S))
    (hp : project (S - 1) (alignMask S ((S - 1) :: List.range (S - 1)) o M) = B) :
    bulkFinal cp = B := by
  unfold bulkFinal; rw [h]; exact hp

theorem minPerm_steps {m : ℕ} {R Q5 Q4 Q3 Q2 Q1 Q0 M5 M4 M3 M2 M1 H : List ℕ}
    (h5 : permPlanes EdgePerm.e321⁻¹ m R = Q5) (s5 : minPlanes m Q5 R = M5)
    (h4 : permPlanes EdgePerm.e312⁻¹ m R = Q4) (s4 : minPlanes m Q4 M5 = M4)
    (h3 : permPlanes EdgePerm.e231⁻¹ m R = Q3) (s3 : minPlanes m Q3 M4 = M3)
    (h2 : permPlanes EdgePerm.e213⁻¹ m R = Q2) (s2 : minPlanes m Q2 M3 = M2)
    (h1 : permPlanes EdgePerm.e132⁻¹ m R = Q1) (s1 : minPlanes m Q1 M2 = M1)
    (h0 : permPlanes EdgePerm.e123⁻¹ m R = Q0) (s0 : minPlanes m Q0 M1 = H) :
    minPerm m R = H := by
  subst h5 s5 h4 s4 h3 s3 h2 s2 h1 s1 h0 s0
  rfl

end Bulk
end FourColor

namespace FourColor
namespace Bulk

theorem alignMask_nil_chain (S : ℕ) (os : List ℕ) (M : ℕ) : alignMask S [] os M = M := by
  cases os <;> rfl

theorem alignMask_eq_chain {S t : ℕ} {ts os : List ℕ} {M B : ℕ}
    (hr : alignMask S ts os M = B) : alignMask S (t :: ts) (t :: os) M = B := by
  rw [alignMask_cons_eq]; exact hr

theorem alignMask_ne_chain {S s t : ℕ} {ts os : List ℕ} {M A B : ℕ} (h : s ≠ t)
    (hs : swapAll S s t M = A) (hr : alignMask S ts (os.map (tau s t)) A = B) :
    alignMask S (t :: ts) (s :: os) M = B := by
  have : alignMask S (t :: ts) (s :: os) M = alignMask S ts (os.map (tau s t)) (swapAll S s t M) := by
    simp only [alignMask, h, ↓reduceIte]
  rw [this, hs, hr]

end Bulk
end FourColor

namespace FourColor
namespace Bulk

theorem bulkFinalState_R (n : ℕ) (rp : CProg) : bulkFinalState (.R n :: rp) = bulkFinalState rp := rfl

theorem bulkFinalState_U (rp : CProg) :
    bulkFinalState (.U :: rp) = bulkFold rp (2 ^ 36 ||| 1, [0, 1, 2, 3], 4) := rfl

theorem bulkFinalState_R' (rp : CProg) : bulkFinalState (.R' :: rp) = bulkFold rp (bulkStep .R' (1, [0, 1], 2)) := rfl

theorem bulkFinalState_H (rp : CProg) : bulkFinalState (.H :: rp) = bulkFold rp (bulkStep .H (1, [0, 1], 2)) := rfl

theorem bulkFinalState_K (rp : CProg) : bulkFinalState (.K :: rp) = bulkFold rp (bulkStep .K (1, [0, 1], 2)) := rfl

theorem bulkFinalState_A (rp : CProg) : bulkFinalState (.A :: rp) = bulkFold rp (bulkStep .A (1, [0, 1], 2)) := rfl

end Bulk
end FourColor

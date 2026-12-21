import FourColor.Discharge

/-!
# Selecting the rules of one hub arity, chunk by chunk

`pickSourceDrules n theDrules` and `pickTargetDrules conv n theDrules` run over every discharge rule.  Checked by one
kernel computation, the selection needs several GB; these lemmas let it be checked on chunks of `slackDrules` instead.
-/

namespace FourColor

/-- The rules of `baseDrules` before the share rule's donor patterns. -/
def headDrules : List Part :=
  [drule1, drule1, drule2, drule2', drule3, drule3', drule4, drule4', drule5,
    drule6, drule7, drule8, drule9, drule10, drule10',
    drule11, drule12, drule13, drule14, drule15, drule16, drule17, drule18, drule19,
    drule20, drule21, drule22, drule23, drule24, drule25, drule26, drule27, drule28, drule29,
    drule30, drule31, drule31', drule32]

theorem baseDrules_eq : baseDrules = headDrules ++ slackDrules := rfl

/-- Chunk `i` of `slackDrules`, of length `L` (the last one may be shorter). -/
def slackChunk (L i : ℕ) : List Part := (slackDrules.drop (i * L)).take L

theorem symmetrizeDrules_append (a b : List Part) :
    symmetrizeDrules (a ++ b) = symmetrizeDrules a ++ symmetrizeDrules b := by
  induction a with
  | nil => rfl
  | cons p rs ih =>
    simp only [List.cons_append, symmetrizeDrules]
    split <;> simp [ih]

theorem pickSourceDrules_append (n : ℕ) (a b : List Part) :
    pickSourceDrules n (a ++ b) = pickSourceDrules n a ++ pickSourceDrules n b := by
  simp [pickSourceDrules, List.filter_append]

theorem pickTargetDrules_append (conv : Part → PRange × Part) (n : ℕ) (a b : List Part) :
    pickTargetDrules conv n (a ++ b) = pickTargetDrules conv n a ++ pickTargetDrules conv n b := by
  induction a with
  | nil => rfl
  | cons p rs ih =>
    simp only [List.cons_append, pickTargetDrules]
    split <;> simp [ih]

end FourColor

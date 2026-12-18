import FourColor.RedPart
/-!
A hinted reducibility test: test only the walk step `k`, instead of every step
until one succeeds. Any hint is sound; a wrong one only makes the test fail.
-/
set_option autoImplicit false
namespace FourColor

/-- The walk step `k` places after `pl`, `pr`. -/
def redStepAt (redRec : Part → Bool) (ahub : QArity) (p0l p0r : Part) (qt : QuizTree) :
    Part → Part → ℕ → Bool
  | pl, pr, 0 => redZpartStep redRec ahub p0l p0r qt pl pr
  | pl, pr, k + 1 => redStepAt redRec ahub p0l p0r qt (Part.shift pr pl) (pr.drop 1) k

theorem redZpartRec_of_stepAt (redRec : Part → Bool) (ahub : QArity) (p0l p0r : Part)
    (qt : QuizTree) : ∀ (d k : ℕ) (pl pr : Part), k < d →
      redStepAt redRec ahub p0l p0r qt pl pr k = true →
      redZpartRec redRec ahub p0l p0r qt pl pr d = true
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | d + 1, 0, pl, pr, _, h => by
    rw [redZpartRec, Bool.or_eq_true]; exact Or.inl h
  | d + 1, k + 1, pl, pr, hk, h => by
    rw [redZpartRec, Bool.or_eq_true]
    exact Or.inr (redZpartRec_of_stepAt redRec ahub p0l p0r qt d k _ _ (by omega) h)

/-- `redpart`, testing only walk step `k`. -/
def redpartAt (qt : QuizTree) (k : ℕ) (p : Part) : Bool :=
  decide (p.size = (QArity.ofArity p.size).toNat) && Nat.blt k (QArity.ofArity p.size).toNat &&
    match p.size * 12 with
    | 0 => false
    | d + 1 => redStepAt (redpartLoop qt (QArity.ofArity p.size) d) (QArity.ofArity p.size)
        p.rev p qt (p.rev.drop 1) (Part.shift p.rev p) k

theorem redpart_of_at (qt : QuizTree) (k : ℕ) (p : Part) (h : redpartAt qt k p = true) :
    redpart qt p = true := by
  simp only [redpartAt, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [redpart, h1]
  simp only [decide_true, Bool.true_and]
  revert h3
  cases p.size * 12 with
  | zero => intro h; exact absurd h (by simp)
  | succ d =>
    intro h3
    rw [redpartLoop, redZpart]
    exact redZpartRec_of_stepAt _ _ _ _ _ _ k _ _ h2 h3

/-- The reducibility test with a hint table: the hint of a part of code `c` is
the base-16 digit `c % M` of `H`; digit 15 means no hint. -/
def redH (qt : QuizTree) (H M : ℕ) (q : Part) (c : ℕ) : Bool :=
  redHk qt q ((H >>> (4 * (c % M))) % 16)
where
  /-- The test with hint digit `k`. -/
  redHk (qt : QuizTree) (q : Part) (k : ℕ) : Bool :=
    cond (Nat.beq k 15) (redpart qt q) (redpartAt qt k q)

theorem redH_sound (qt : QuizTree) (H M : ℕ) (q : Part) (c : ℕ) (h : redH qt H M q c = true) :
    redpart qt q = true := by
  simp only [redH, redH.redHk] at h
  generalize (H >>> (4 * (c % M))) % 16 = k at h
  cases hk : Nat.beq k 15 with
  | true => rw [hk] at h; exact h
  | false => rw [hk] at h; exact redpart_of_at qt k q h

end FourColor

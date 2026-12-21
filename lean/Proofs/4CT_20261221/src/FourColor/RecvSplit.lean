import FourColor.RedpartSound

/-!
# Splitting the receiver bound by top-level branch

`checkDbound1Rec redp m p rs ns` runs one branch per rule `r` of `rs` (the rule applies: recurse
on `p.meet r` with the rules that still straddle) and then continues with the rest.  The branches
are independent, so they can be checked as separate theorems over ranges of rule indices; kernel
memory follows the work of each theorem.  Same idea as `FastHub/Split1.lean`, with the same credit.
-/

namespace FourColor

/-- Branch `k` of `checkDbound1Rec redp m p rs ns` at the top level (with the guard that skips it
once too few rules remain). -/
def takeB (redp : Part → Bool) (m : ℕ) (p r : Part) (rs : List Part) (ns : ℕ) : Bool :=
  if rs.length < ns then true
  else
    match ns - (sortDrules (p.meet r) rs).nbForced with
    | 0 => redp (p.meet r)
    | ns' + 1 => checkDbound1Rec redp m (p.meet r) (sortDrules (p.meet r) rs).straddling ns'

/-- `checkDbound1Rec` holds once every top-level branch holds. -/
theorem checkDbound1Rec_of_take (redp : Part → Bool) (p : Part) (ns : ℕ) :
    ∀ (rs : List Part) (m : ℕ), rs.length < m →
      (∀ k, k < rs.length →
        takeB redp (m - k - 1) p (rs.getD k (Part.free 0)) (rs.drop (k + 1)) ns = true) →
      checkDbound1Rec redp m p rs ns = true := by
  intro rs
  induction rs with
  | nil =>
    intro m hm _
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    simp [checkDbound1Rec]
  | cons r rs ih =>
    intro m hm hk
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by simp at hm; omega⟩
    have h0 := hk 0 (by simp)
    have h1 := ih m' (by simp at hm; omega) (fun k hk' => by
      have := hk (k + 1) (by simp; omega)
      have e : m' + 1 - (k + 1) - 1 = m' - k - 1 := by omega
      simpa [e] using this)
    simp only [Nat.sub_zero, Nat.add_sub_cancel, List.getD_cons_zero, List.drop_succ_cons,
      List.drop_zero] at h0
    unfold checkDbound1Rec
    split
    · rfl
    · rename_i hlt
      simp only [takeB, hlt] at h0
      simp only [h1, Bool.and_true]
      exact h0

/-- A range check gives every index in its range. -/
theorem all_range'_mem {f : ℕ → Bool} {a n k : ℕ} (h : (List.range' a n).all f = true)
    (h1 : a ≤ k) (h2 : k < a + n) : f k = true :=
  List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨h1, h2⟩)

/-- Top-level branch `k` of the receiver check against the fork `rf` (`L` straddling rules, `f`
forced ones). -/
def recvT {n : ℕ} (rf : DruleFork Part.conversePart n) (L f k : ℕ) : Bool :=
  let p := Part.splitPart .spoke 2 8 false (Part.free n)
  let rs := (sortDrules p rf.source).straddling
  takeB theRedpart (L + 1 - k - 1) p (rs.getD k (Part.free 0)) (rs.drop (k + 1)) (5 - f)

end FourColor

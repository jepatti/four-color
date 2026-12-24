module

public import Fam.Round

@[expose] public section

/-!
# What all inner faces of a member look like

`C.Looks w r` says what lies round every inner face of a configuration, step by step: the sizes `w` lie round the hub, in order, and each entry
`(j, i, v)` of `r` crosses side `i` of face `j` and finds a face with the sizes `v` round it. The hub is face 0, the entries of `r` are the
faces 1, 2, …, sides are counted from the one where the face was entered, and `0` stands for a ring face.
-/

namespace FCT.Dred.Conf
variable (C : Conf)

/-- the faces that are found from the faces with the darts `ds` -/
def Walk : List ℕ → List (ℕ × ℕ × List ℕ) → Prop
  | _, [] => True
  | ds, (j, i, w) :: r => C.Around (C.across (ds.getD j 0) i) w ∧ Walk (ds ++ [C.across (ds.getD j 0) i]) r

/-- **What the configuration looks like**: `w` round the hub, then the other faces. -/
def Looks (w : List ℕ) (r : List (ℕ × ℕ × List ℕ)) : Prop := ∃ y, C.Around y w ∧ C.Walk [y] r

def walkOK : List ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | ds, (j, i, w) :: r => C.aroundOK (C.across (ds.getD j 0) i) w && walkOK (ds ++ [C.across (ds.getD j 0) i]) r

variable {C}

theorem walk_of : ∀ {ds r}, C.walkOK ds r = true → C.Walk ds r
  | _, [], _ => trivial
  | _, (_, _, _) :: _, h => by
    simp only [walkOK, Bool.and_eq_true] at h
    exact ⟨around_of h.1, walk_of h.2⟩

/-- the check for one configuration -/
theorem looks_of (y : ℕ) {w : List ℕ} {r : List (ℕ × ℕ × List ℕ)} (h : (C.aroundOK y w && C.walkOK [y] r) = true) : C.Looks w r := by
  rw [Bool.and_eq_true] at h
  exact ⟨y, around_of h.1, walk_of h.2⟩

end FCT.Dred.Conf

namespace Fam.Piece
open FCT FCT.Dred FCT.Dred.Conf

variable {P : Piece}

/-- the check of `Walk` for all members: `none` stands for the hub, which has `L` sides before the run -/
def walkOK (P : Piece) (L : ℕ) : List ℕ → List (ℕ × ℕ × List (Option ℕ)) → Bool
  | _, [] => true
  | ds, (j, i, w) :: r =>
    let z := P.e0 (P.st^[i] (ds.getD j 0))
    P.acrossOK (ds.getD j 0) i && P.aroundOK z w &&
    ((List.range w.length).all fun t => (w.getD t none).isSome || (List.range L).any fun j => Nat.beq (P.e0 (P.st^[t] z)) (P.st^[j] (niS P.a0))) &&
    P.walkOK L (ds ++ [z]) r

/-- the entries of the member with a hub of `N` sides -/
def fill (N : ℕ) (r : List (ℕ × ℕ × List (Option ℕ))) : List (ℕ × ℕ × List ℕ) := r.map fun (j, i, w) => (j, i, w.map (·.getD N))

theorem walk_of (hP : P.Ok) {n : ℕ} (hn : 2 ≤ n) {h : List ℕ} (hh : P.hubOK h = true) :
    ∀ {ds r}, P.walkOK h.length ds r = true → (P.conf n).Walk ds (fill (h.length + (n + 1)) r)
  | _, [], _ => trivial
  | ds, (j, i, w) :: r, H => by
    simp only [walkOK, Bool.and_eq_true] at H
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := H
    have e := Piece.across_of hP hn h1
    refine ⟨?_, ?_⟩
    · rw [e]
      refine Piece.around_of hP hn h2 fun t ht hw => ?_
      have := List.all_eq_true.1 h3 t (List.mem_range.2 ht)
      rw [show w.getD t none = none by rw [List.getD_eq_getElem?_getD, hw]; rfl] at this
      simp only [Option.isSome_none, Bool.false_or, List.any_eq_true, List.mem_range] at this
      obtain ⟨j, hj, hj'⟩ := this
      rw [Nat.eq_of_beq_eq_true hj']
      exact Piece.hub_size hP hn hh hj
    · rw [e]; exact walk_of hP hn hh h4

/-- **What a member looks like**, for all members at once. -/
theorem looks_of (hP : P.Ok) {n : ℕ} (hn : 2 ≤ n) {h : List ℕ} {r : List (ℕ × ℕ × List (Option ℕ))} (hh : P.hubOK h = true)
    (hr : P.walkOK h.length [niS P.a0] r = true) :
    (P.conf n).Looks (h ++ List.replicate (n + 1) 5) (fill (h.length + (n + 1)) r) :=
  ⟨_, Piece.hub_of hP hn hh, walk_of hP hn hh hr⟩

end Fam.Piece

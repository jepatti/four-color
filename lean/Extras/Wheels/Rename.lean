module

public import FCT.Place

@[expose] public section

/-!
# The same configuration with other names

`reducible_rename`: if the darts of `B` are darts of `A` by other names, then every map in which `A` occurs also has `B`, and so `A` is
reducible when `B` is. `names` finds the names, by following the edges and corners from one dart.
-/

namespace Wheels

open FCT.Dred FCT.Map

/-- names for the darts of `B`: the dart `0` gets the name `a`, and the others follow -/
def names (A B : Conf) (a : ℕ) : List ℕ :=
  let start := (List.replicate B.m A.m).set 0 a
  let pass := fun (l : List ℕ) => (List.range B.m).foldl (fun l y =>
    let x := get l y
    if x = A.m then l else ((l.set (B.nC y) (A.nC x)).set (B.nC (B.nC y)) (A.nC (A.nC x))).set (B.eC y) (if B.eC y = y then x else A.eC x)) l
  (List.range 8).foldl (fun l _ => pass l) start

/-- no number twice -/
def noDup : List ℕ → Bool
  | [] => true
  | x :: l => l.all (fun y => !Nat.beq x y) && noDup l

theorem nodup_of : ∀ {l : List ℕ}, noDup l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: l, h => by
    simp only [noDup, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
    exact List.nodup_cons.2 ⟨fun hx => by have := h.1 x hx; simp at this, nodup_of h.2⟩

/-- what the names have to satisfy -/
def renames (A B : Conf) (l : List ℕ) : Bool :=
  l.length == B.m && noDup l && (List.range B.m).all fun y => decide (get l y < A.m) && get l (B.nC y) == A.nC (get l y) &&
    (!B.inner y || (A.inner (get l y) && get l (B.eC y) == A.eC (get l y)))

theorem reducible_rename {A B : Conf} {l : List ℕ} (h : renames A B l = true) (hB : Reducible B) : Reducible A := by
  simp only [renames, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨hl, hd⟩, h⟩ := h
  intro D _ _ G hG o
  refine hB D G hG ⟨fun y => o.φ (get l y), fun y hy y' hy' e => ?_, fun y hy => ?_, fun y hy hi => ?_⟩
  · have e' := o.inj _ (h y hy).1.1 _ (h y' hy').1.1 e
    simp only [FCT.Dred.get, List.getD_eq_getElem _ _ (hl ▸ hy), List.getD_eq_getElem _ _ (hl ▸ hy')] at e'
    exact (nodup_of hd).getElem_inj_iff.1 e'
  · rw [o.hn _ (h y hy).1.1, (h y hy).1.2]
  · obtain h' | ⟨h1, h2⟩ := (h y hy).2
    · rw [hi] at h'; exact absurd h' (by simp)
    · rw [o.he _ (h y hy).1.1 h1, h2]

end Wheels

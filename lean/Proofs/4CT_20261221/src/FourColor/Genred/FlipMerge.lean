import FourColor.Genred.FlipChord

set_option autoImplicit false

/-!
# Flip, then contract the new E-link: a merge at distance two

The reducers G3, G4 flip an E-link `d` and then contract the NEW E-link (the
chord joining the two faces `fa1 d`, `fb1 d`).  Seen from `G` this merges two faces at
distance two, which is not a contraction of `G`.  `ccColoring_unflip` does not apply, since it
needs `d` uncontracted in the flipped map.

`FlipOK.ccColoring_unflip_merge`: a contract coloring of `G.flip d` for `d :: cc` reads back
on `G` exactly as before (contract `d :: cc` or `cc`, decided by the two old faces), but the
chord inequality becomes an EQUALITY: the two faces the new E-link joins get the same color.

So a "flip + contract the chord" step contributes a pair the ring coloring must MERGE, where a
plain flip contributes a pair it must SEPARATE.
-/

namespace FourColor.Hypermap

open Equiv Equiv.Perm

variable {D : Type*} [DecidableEq D] {G : Hypermap D} {d : D}

/-- **Flip, then contract the new E-link, read back on `G`.** -/
theorem FlipOK.ccColoring_unflip_merge (h : G.FlipOK d) (hp : G.Plain) {cc : List D}
    {k : D → Color} (hk : (G.flip d).CcColoring (d :: cc) k) (hd : d ∉ G.insertE cc) :
    (G.CcColoring (d :: cc) (unflipCol G d k) ∨ G.CcColoring cc (unflipCol G d k)) ∧
    unflipCol G d k (G.fa1 d) = unflipCol G d k (G.fb1 d) := by
  have hed : G.fed d ∉ G.insertE cc := fun hm => hd (by
    have := edge_mem_insertE' hp hm; rwa [fed, hp.edge_edge] at this)
  have hface := h.unflip_face hp hk.face
  have hedge_d : G.edge d = G.fed d := rfl
  have hedge_ed : G.edge (G.fed d) = d := hp.edge_edge d
  -- off the flipped E-link the contract is `cc`
  have hoff : ∀ x, x ≠ d → x ≠ G.fed d →
      (unflipCol G d k (G.edge x) = unflipCol G d k x ↔ x ∈ G.insertE cc) := by
    intro x x0 x1
    have e0 : G.edge x ≠ d := fun e => x1 (edge_eq_d_of_plain hp e)
    have e1 : G.edge x ≠ G.fed d := fun e => x0 (edge_eq_ed_of_plain hp e)
    rw [unflipCol_other _ e0 e1, unflipCol_other _ x0 x1]
    have := hk.edge x
    rw [insertE_flip] at this
    refine (show k (G.edge x) = k x ↔ x ∈ G.insertE (d :: cc) from this).trans ?_
    simp only [insertE_cons, List.mem_cons, x0, hedge_d, x1, false_or]
  refine ⟨?_, ?_⟩
  · by_cases heq : k (G.fa2 d) = k (G.fb2 d)
    · refine Or.inl ⟨?_, hface⟩
      intro x
      by_cases x0 : x = d
      · subst x0
        simp only [insertE_cons, List.mem_cons, true_or, iff_true]
        rw [hedge_d, unflipCol_ed h, unflipCol_d]; exact heq
      by_cases x1 : x = G.fed d
      · subst x1
        simp only [insertE_cons, List.mem_cons, hedge_d, true_or, or_true, iff_true]
        rw [hedge_ed, unflipCol_ed h, unflipCol_d]; exact heq.symm
      rw [hoff x x0 x1]
      simp only [insertE_cons, List.mem_cons, x0, hedge_d, x1, false_or]
    · refine Or.inr ⟨?_, hface⟩
      intro x
      by_cases x0 : x = d
      · subst x0
        rw [hedge_d, unflipCol_ed h, unflipCol_d]
        exact ⟨fun e => absurd e heq, fun m => absurd m hd⟩
      by_cases x1 : x = G.fed d
      · subst x1
        rw [hedge_ed, unflipCol_ed h, unflipCol_d]
        exact ⟨fun e => absurd e.symm heq, fun m => absurd m hed⟩
      exact hoff x x0 x1
  · -- the chord is contracted in the flipped map, so its two faces share a color
    rw [unflipCol_other k (Ne.symm h.h1) h.h7, unflipCol_other k (Ne.symm h.h4) (Ne.symm h.h13)]
    have h1 : k (G.fa1 d) = k d := by
      have := hk.face d; rwa [h.flip_face_d hp] at this
    have h2 : k (G.fb1 d) = k (G.fed d) := by
      have := hk.face (G.fed d); rwa [h.flip_face_ed] at this
    have h3 : k ((G.flip d).edge d) = k d :=
      (hk.edge d).mpr (by simp [insertE_cons])
    rw [h1, h2]
    exact h3.symm

end FourColor.Hypermap

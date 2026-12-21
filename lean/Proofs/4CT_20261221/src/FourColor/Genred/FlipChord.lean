import FourColor.Genred.FlipUnflip

set_option autoImplicit false

/-!
# The new edge of a flip stays properly colored

`FlipOK.ccColoring_unflip` reads a contract coloring of `G.flip d` back on `G`, but forgets
that the flipped map's coloring is proper across the NEW E-link `{d, edge d}`, which in
`G.flip d` separates the faces of `fa1 d` and `fb1 d`.  General reducers ("delete and
refill") need exactly that inequality: it is the chord of the filling.

* `FlipOK.unflip_chord`: for a contract coloring `k` of `G.flip d` with `d` not contracted,
  `unflipCol G d k (fa1 d) ≠ unflipCol G d k (fb1 d)`.
* `FlipOK.ccColoring_unflip_chord`: `ccColoring_unflip` together with the chord inequality.
-/

namespace FourColor.Hypermap
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] {G : Hypermap D} {d : D}

/-- In the flipped map the flipped dart lies in the face of `fa1 d`. -/
theorem FlipOK.flip_face_d (h : G.FlipOK d) (hp : G.Plain) : (G.flip d).face d = G.fa1 d := by
  rw [flip_face_apply, h.face_d hp, Perm.inv_eq_iff_eq, h.sig_a1]

/-- In the flipped map the other half of the flipped E-link lies in the face of `fb1 d`. -/
theorem FlipOK.flip_face_ed (h : G.FlipOK d) : (G.flip d).face (G.fed d) = G.fb1 d := by
  rw [flip_face_apply, h.face_ed, Perm.inv_eq_iff_eq, h.sig_b1]

/-- **The chord inequality.**  A contract coloring of the flipped map that does not contract
the flipped E-link gives different colors to the two faces the new E-link joins; the same
holds for the coloring read back on `G`. -/
theorem FlipOK.unflip_chord (h : G.FlipOK d) (hp : G.Plain) {cc : List D} {k : D → Color}
    (hk : (G.flip d).CcColoring cc k) (hd : d ∉ G.insertE cc) :
    unflipCol G d k (G.fa1 d) ≠ unflipCol G d k (G.fb1 d) := by
  rw [unflipCol_other k (Ne.symm h.h1) h.h7, unflipCol_other k (Ne.symm h.h4) (Ne.symm h.h13)]
  have h1 : k (G.fa1 d) = k d := by
    have := hk.face d; rwa [h.flip_face_d hp] at this
  have h2 : k (G.fb1 d) = k (G.fed d) := by
    have := hk.face (G.fed d); rwa [h.flip_face_ed] at this
  rw [h1, h2]
  intro e
  have hd' : d ∉ (G.flip d).insertE cc := by rwa [insertE_flip]
  exact hd' ((hk.edge d).mp e.symm)

/-- `ccColoring_unflip` with the chord inequality attached. -/
theorem FlipOK.ccColoring_unflip_chord (h : G.FlipOK d) (hp : G.Plain) {cc : List D}
    {k : D → Color} (hk : (G.flip d).CcColoring cc k) (hd : d ∉ G.insertE cc) :
    (G.CcColoring (d :: cc) (unflipCol G d k) ∨ G.CcColoring cc (unflipCol G d k)) ∧
    unflipCol G d k (G.fa1 d) ≠ unflipCol G d k (G.fb1 d) := by
  refine ⟨?_, h.unflip_chord hp hk hd⟩
  have := h.ccColoring_unflip hp hk hd
  by_cases he : k (G.fa2 d) = k (G.fb2 d)
  · exact Or.inl (this.1 he)
  · exact Or.inr (this.2 he)

end FourColor.Hypermap

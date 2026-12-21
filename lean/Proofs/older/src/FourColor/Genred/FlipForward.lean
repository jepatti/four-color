import FourColor.Genred.FlipChord

set_option autoImplicit false

/-!
# Colorings carried forward through a flip

Step A4 of the chord-reducer route: the converse of `FlipOK.ccColoring_unflip_chord`.
A contract coloring of `G` for `d :: cc` or for `cc` that separates the two faces joined by
the new E-link gives a contract coloring of `G.flip d` for `cc`, equal to it off `d`, `edge d`.
-/

namespace FourColor.Hypermap
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] {G : Hypermap D} {d : D}

/-- The coloring of the flipped map: `d` and `edge d` move to the faces of `fa1 d`, `fb1 d`. -/
def flipCol (G : Hypermap D) (d : D) (k : D → Color) : D → Color := fun x =>
  if x = d then k (G.fa1 d) else if x = G.fed d then k (G.fb1 d) else k x

theorem flipCol_d (k : D → Color) : flipCol G d k d = k (G.fa1 d) := by simp [flipCol]

theorem flipCol_ed (h : G.FlipOK d) (k : D → Color) : flipCol G d k (G.fed d) = k (G.fb1 d) := by
  simp [flipCol, Ne.symm h.h3]

theorem flipCol_other (k : D → Color) {x : D} (h0 : x ≠ d) (h1 : x ≠ G.fed d) :
    flipCol G d k x = k x := by simp [flipCol, h0, h1]

/-- **Forward flip.**  `k` is constant on the faces of `G`, proper or contracted on every
E-link other than `d` exactly as `cc` says, and separates `fa1 d` from `fb1 d`.  Then
`flipCol G d k` is a contract coloring of `G.flip d` for `cc`. -/
theorem FlipOK.ccColoring_flip (h : G.FlipOK d) (hp : G.Plain) {cc : List D} {k : D → Color}
    (hface : ∀ x, k (G.face x) = k x)
    (hedge : ∀ x, x ≠ d → x ≠ G.fed d → (k (G.edge x) = k x ↔ x ∈ G.insertE cc))
    (hd : d ∉ G.insertE cc) (hne : k (G.fa1 d) ≠ k (G.fb1 d)) :
    (G.flip d).CcColoring cc (flipCol G d k) := by
  have hed : G.fed d ∉ G.insertE cc := fun hm => hd (by
    have := edge_mem_insertE' hp hm; rwa [fed, hp.edge_edge] at this)
  -- colors of `edge z` from the node before `z`
  have kedge : ∀ {z w : D}, G.node w = z → k (G.edge z) = k w := fun {z w} hw => by
    rw [← hface (G.edge z), face_edge_eq hw]
  refine ⟨?_, ?_⟩
  · intro x
    rw [insertE_flip]
    change flipCol G d k (G.edge x) = flipCol G d k x ↔ _
    by_cases hx0 : x = d
    · subst hx0
      rw [show G.edge x = G.fed x from rfl, flipCol_ed h, flipCol_d]
      exact ⟨fun e => absurd e.symm hne, fun hm => absurd hm hd⟩
    by_cases hx1 : x = G.fed d
    · subst hx1
      rw [show G.edge (G.fed d) = d from hp.edge_edge d, flipCol_d, flipCol_ed h]
      exact ⟨fun e => absurd e hne, fun hm => absurd hm hed⟩
    have e0 : G.edge x ≠ d := fun e => hx1 (edge_eq_d_of_plain hp e)
    have e1 : G.edge x ≠ G.fed d := fun e => hx0 (edge_eq_ed_of_plain hp e)
    rw [flipCol_other _ e0 e1, flipCol_other _ hx0 hx1]
    exact hedge x hx0 hx1
  · -- faces: `k' (σ⁻¹ y) = k' (edge (node y))` for every `y`
    have aux : ∀ y, flipCol G d k ((G.flipSigma d)⁻¹ y) = flipCol G d k (G.edge (G.node y)) := by
      have off : ∀ z, z ≠ G.fb2 d → z ≠ G.fa2 d →
          flipCol G d k (G.edge (G.node z)) = k (G.edge (G.node z)) := by
        intro z hz1 hz2
        apply flipCol_other
        · intro he
          have := edge_eq_d_of_plain hp he
          apply hz1; apply G.node.injective; rw [this]; exact h.n2.symm
        · intro he
          have := edge_eq_ed_of_plain hp he
          apply hz2; apply G.node.injective; rw [this]; exact h.n1.symm
      intro y
      by_cases hyd : y = d
      · subst y
        rw [inv_apply_of h.sig_b2, flipCol_other _ (Ne.symm h.h5) (Ne.symm h.h14),
          off _ h.h5 h.h2, kedge rfl, ← hface d, h.face_d hp]
      by_cases hya1 : y = G.fa1 d
      · subst y
        rw [inv_apply_of h.sig_d, flipCol_d, off _ h.h9 h.h6, kedge rfl]
      by_cases hya2 : y = G.fa2 d
      · subst y
        rw [inv_apply_of h.sig_b1, flipCol_other _ (Ne.symm h.h4) (Ne.symm h.h13), h.n1]
        exact (flipCol_ed h k).symm
      by_cases hyed : y = G.fed d
      · subst y
        rw [inv_apply_of h.sig_a2, flipCol_other _ (Ne.symm h.h2) h.h10,
          off _ h.h14 (Ne.symm h.h10), kedge rfl, ← hface (G.fed d), h.face_ed]
      by_cases hyb1 : y = G.fb1 d
      · subst y
        rw [inv_apply_of h.sig_ed, flipCol_ed h, off _ h.h15 (Ne.symm h.h11), kedge rfl]
      by_cases hyb2 : y = G.fb2 d
      · subst y
        rw [inv_apply_of h.sig_a1, flipCol_other _ (Ne.symm h.h1) h.h7, h.n2, fed,
          hp.edge_edge, flipCol_d]
      · rw [inv_apply_of (h.sig_other hyd hya1 hya2 hyed hyb1 hyb2), flipCol_other _ hyd hyed,
          off _ hyb2 hya2]
        have := hface (G.edge (G.node y)); rw [G.nodeK] at this; exact this
    intro x
    have := aux (G.face x)
    rw [G.faceK] at this
    rw [flip_face_apply]; exact this

/-- Forward flip from a contract coloring of `G` for `d :: cc`. -/
theorem FlipOK.ccColoring_flip_cons (h : G.FlipOK d) (hp : G.Plain) {cc : List D}
    {k : D → Color} (hk : G.CcColoring (d :: cc) k) (hd : d ∉ G.insertE cc)
    (hne : k (G.fa1 d) ≠ k (G.fb1 d)) : (G.flip d).CcColoring cc (flipCol G d k) :=
  h.ccColoring_flip hp hk.face (fun x h0 h1 => by
    rw [hk.edge, insertE_cons]; simp [h0, show x ≠ G.edge d from h1]) hd hne

/-- Forward flip from a contract coloring of `G` for `cc`. -/
theorem FlipOK.ccColoring_flip_same (h : G.FlipOK d) (hp : G.Plain) {cc : List D}
    {k : D → Color} (hk : G.CcColoring cc k) (hd : d ∉ G.insertE cc)
    (hne : k (G.fa1 d) ≠ k (G.fb1 d)) : (G.flip d).CcColoring cc (flipCol G d k) :=
  h.ccColoring_flip hp hk.face (fun x _ _ => hk.edge x) hd hne

end FourColor.Hypermap

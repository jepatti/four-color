import FourColor.Genred.FlipTwo
import FourColor.Genred.FlipMerge
import FourColor.Genred.FlipForward

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# One separating flip and one merging flip

The reducers G3, G4 flip two E-links `s` and `m` and then contract the new E-link
at `m`.  Seen from the unflipped map, `s` is an ordinary chord (its two new neighbours get
different colors) and `m` is a MERGE (its two new neighbours get the same color).

Map-level pieces, for any plain hypermap:

* `FlipOK.ccColoring_flip_merge`: the forward direction of `FlipOK.ccColoring_unflip_merge`.
* `FlipApart.ccColoring_unflip_sep_merge`: a coloring of `(G.flip s).flip m` contracting `m`,
  read back on `G`: four contract cases, an inequality at `s`, an equality at `m`.
* `noContractRing_single`: a contract of ONE E-link has a contract ring only when its two
  faces share a second E-link.
* `FlipOK.noContractRing_flip_merge`, `FlipApart.not_adj_flip`: so the merge is legal as soon
  as the two merged faces are not adjacent in `G` and are not the two faces joined by `s`.
-/

namespace FourColor.Hypermap
open Equiv Equiv.Perm

section Forward
variable {D : Type*} [DecidableEq D] {G : Hypermap D} {d : D}

/-- **Forward merge.**  `k` is constant on the faces of `G`, proper or contracted on every
E-link other than `d` exactly as `cc` says, and gives `fa1 d` and `fb1 d` the SAME color.
Then `flipCol G d k` is a contract coloring of `G.flip d` for `d :: cc`. -/
theorem FlipOK.ccColoring_flip_merge (h : G.FlipOK d) (hp : G.Plain) {cc : List D}
    {k : D → Color} (hface : ∀ x, k (G.face x) = k x)
    (hedge : ∀ x, x ≠ d → x ≠ G.fed d → (k (G.edge x) = k x ↔ x ∈ G.insertE cc))
    (heq : k (G.fa1 d) = k (G.fb1 d)) :
    (G.flip d).CcColoring (d :: cc) (flipCol G d k) := by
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
      exact ⟨fun _ => by simp [insertE_cons], fun _ => heq.symm⟩
    by_cases hx1 : x = G.fed d
    · subst hx1
      rw [show G.edge (G.fed d) = d from hp.edge_edge d, flipCol_d, flipCol_ed h]
      exact ⟨fun _ => by simp [insertE_cons, fed], fun _ => heq⟩
    have e0 : G.edge x ≠ d := fun e => hx1 (edge_eq_d_of_plain hp e)
    have e1 : G.edge x ≠ G.fed d := fun e => hx0 (edge_eq_ed_of_plain hp e)
    rw [flipCol_other _ e0 e1, flipCol_other _ hx0 hx1]
    refine (hedge x hx0 hx1).trans ?_
    simp only [insertE_cons, List.mem_cons, hx0, show x ≠ G.edge d from hx1, false_or]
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

/-- Forward merge from a contract coloring of `G` for `d :: cc`. -/
theorem FlipOK.ccColoring_flip_merge_cons (h : G.FlipOK d) (hp : G.Plain) {cc : List D}
    {k : D → Color} (hk : G.CcColoring (d :: cc) k) (heq : k (G.fa1 d) = k (G.fb1 d)) :
    (G.flip d).CcColoring (d :: cc) (flipCol G d k) :=
  h.ccColoring_flip_merge hp hk.face (fun x h0 h1 => by
    rw [hk.edge, insertE_cons]; simp [h0, show x ≠ G.edge d from h1]) heq

/-- Forward merge from a contract coloring of `G` for `cc`. -/
theorem FlipOK.ccColoring_flip_merge_same (h : G.FlipOK d) (hp : G.Plain) {cc : List D}
    {k : D → Color} (hk : G.CcColoring cc k) (heq : k (G.fa1 d) = k (G.fb1 d)) :
    (G.flip d).CcColoring (d :: cc) (flipCol G d k) :=
  h.ccColoring_flip_merge hp hk.face (fun x _ _ => hk.edge x) heq

end Forward

section SepMerge
variable {D : Type*} [Finite D] [DecidableEq D] {G : Hypermap D} {s m : D}

/-- The two flipped E-links are different E-links. -/
theorem FlipApart.not_mem_insertE (ha : G.FlipApart s m) : s ∉ G.insertE [m] := by
  intro hm
  simp only [insertE_cons, insertE_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with e | e
  · exact ha m (by simp [flipSupp]) s (by simp [flipSupp]) e.symm
  · exact ha (G.fed m) (by simp [flipSupp]) s (by simp [flipSupp]) e.symm

/-- **Reading back a coloring of `(G.flip s).flip m` that contracts `m`.**  Four contract
cases on `G`; the chord at `s` separates, the chord at `m` merges. -/
theorem FlipApart.ccColoring_unflip_sep_merge (ha : G.FlipApart s m) (hfs : G.FlipOK s)
    (hfm : G.FlipOK m) (hp : G.Plain) {k : D → Color}
    (hk : ((G.flip s).flip m).CcColoring [m] k) :
    ∃ k' : D → Color,
      (G.CcColoring [] k' ∨ G.CcColoring [s] k' ∨ G.CcColoring [m] k' ∨
        G.CcColoring [s, m] k') ∧
      k' (G.fa1 s) ≠ k' (G.fb1 s) ∧ k' (G.fa1 m) = k' (G.fb1 m) := by
  have hfm' : (G.flip s).FlipOK m := ha.flipOK hfm
  have hp₁ : (G.flip s).Plain := flip_plain _ _ hp
  obtain ⟨hcase, heq⟩ := hfm'.ccColoring_unflip_merge hp₁ (cc := []) hk (by simp)
  set k₁ := unflipCol (G.flip s) m k with hk₁
  rw [ha.fa1', ha.fb1'] at heq
  have hmove : ∀ x ∈ G.flipSupp m, unflipCol G s k₁ x = k₁ x := by
    intro x hx
    obtain ⟨x0, x3⟩ := ha.ne_d₁ hx
    exact unflipCol_other k₁ x0 x3
  have hA : unflipCol G s k₁ (G.fa1 m) = k₁ (G.fa1 m) :=
    hmove _ (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
  have hB : unflipCol G s k₁ (G.fb1 m) = k₁ (G.fb1 m) :=
    hmove _ (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
  rcases hcase with hc | hc
  · obtain ⟨hcase', hne⟩ := hfs.ccColoring_unflip_chord hp hc ha.not_mem_insertE
    refine ⟨unflipCol G s k₁, ?_, hne, by rw [hA, hB]; exact heq⟩
    rcases hcase' with h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · obtain ⟨hcase', hne⟩ := hfs.ccColoring_unflip_chord hp hc (by simp)
    refine ⟨unflipCol G s k₁, ?_, hne, by rw [hA, hB]; exact heq⟩
    rcases hcase' with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

end SepMerge

/-! ### Merge legality: no contract ring -/

section NoRing
variable {D : Type*} [DecidableEq D] {G : Hypermap D}

/-- **A contract of one E-link has no contract ring** unless its two faces share a second
E-link. -/
theorem noContractRing_single (hp : G.Plain) {y : D}
    (hno : ∀ x, x ≠ G.edge y → G.CFace (G.edge y) x → G.CFace (G.edge x) y → False) :
    ∀ q, ¬ G.ContractRing [y] q := by
  intro q hq
  obtain ⟨⟨hch, hsim⟩, hprop, htail⟩ := hq
  have hmem : ∀ z ∈ G.insertE [y], z = y ∨ z = G.edge y := by
    intro z hz
    simpa only [insertE_cons, insertE_nil, List.mem_cons, List.not_mem_nil, or_false] using hz
  match q, hch, hsim, hprop, htail with
  | [], _, _, hprop, _ => exact hprop
  | [_], _, _, hprop, _ => exact hprop
  | [x, a], hch, _, hprop, htail =>
    have hxa : G.Rlink x a := by
      have := hch.1; rw [List.isChain_cons_cons] at this; exact this.1
    have hax : G.Rlink a x := hch.2 a (by simp) x (by simp)
    have hne : G.edge x ≠ a := hprop
    rcases hmem a (htail a (by simp)) with rfl | rfl
    · refine hno x (fun e => hne ?_) hax hxa
      rw [e, hp.edge_edge]
    · refine hno (G.edge x) hne hxa.symm ?_
      have : G.CFace (G.edge (G.edge y)) x := hax
      rw [hp.edge_edge] at this ⊢
      exact this.symm
  | x :: a :: b :: t, hch, hsim, _, htail =>
    have ha := hmem a (htail a (by simp))
    have hb := hmem b (htail b (by simp))
    have hsim' : (x :: a :: b :: t).Pairwise fun u v => ¬ G.CFace u v := hsim
    rw [List.pairwise_cons, List.pairwise_cons, List.pairwise_cons] at hsim'
    obtain ⟨hx, ha', hb', -⟩ := hsim'
    have hab : ¬ G.CFace a b := ha' b (by simp)
    have hedge : G.edge b = a := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd (Perm.SameCycle.refl _ _) hab
      · exact hp.edge_edge _
      · rfl
      · exact absurd (Perm.SameCycle.refl _ _) hab
    match t, hch, hb', htail with
    | [], hch, _, _ =>
      have hbx : G.Rlink b x := hch.2 b (by simp) x (by simp)
      have : G.CFace a x := by
        have h1 : G.CFace (G.edge b) x := hbx
        rwa [hedge] at h1
      exact hx a (by simp) this.symm
    | c :: t', _, hb', htail =>
      have hc := hmem c (htail c (by simp))
      have hbc : ¬ G.CFace b c := hb' c (by simp)
      have hac : ¬ G.CFace a c := ha' c (by simp)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
        first
        | exact absurd (Perm.SameCycle.refl _ _) hab
        | exact absurd (Perm.SameCycle.refl _ _) hbc
        | exact absurd (Perm.SameCycle.refl _ _) hac

variable {d : D}

/-- **Flip, then contract the new E-link: no contract ring** when the flipped map is
bridgeless and the two faces the new E-link joins were not adjacent in `G`. -/
theorem FlipOK.noContractRing_flip_merge [Fintype D] (h : G.FlipOK d) (hp : G.Plain)
    (hbr : (G.flip d).Bridgeless) (hadj : ¬ G.Adj (G.fb1 d) (G.fa1 d)) :
    ∀ q, ¬ (G.flip d).ContractRing [d] q := by
  refine noContractRing_single (flip_plain _ _ hp) ?_
  intro x hx h1 h2
  have hx3 : x ≠ G.fed d := hx
  have hx0 : x ≠ d := by
    rintro rfl
    exact hbr x (show (G.flip x).CFace x ((G.flip x).edge x) from h1.symm)
  have e0 : G.edge x ≠ d := fun e => hx3 (edge_eq_d_of_plain hp e)
  have e3 : G.edge x ≠ G.fed d := fun e => hx0 (edge_eq_ed_of_plain hp e)
  -- the two faces of the new E-link, named by darts the flip does not move
  have c1 : (G.flip d).CFace (G.fed d) (G.fb1 d) := by
    have := (G.flip d).cface_face (G.fed d); rwa [h.flip_face_ed] at this
  have c2 : (G.flip d).CFace d (G.fa1 d) := by
    have := (G.flip d).cface_face d; rwa [h.flip_face_d hp] at this
  have g1 : G.CFace (G.fb1 d) x :=
    (h.cface_iff hp (Ne.symm h.h4) (Ne.symm h.h13) hx0 hx3).mp (c1.symm.trans h1)
  have g2 : G.CFace (G.edge x) (G.fa1 d) :=
    (h.cface_iff hp e0 e3 (Ne.symm h.h1) h.h7).mp
      ((show (G.flip d).CFace (G.edge x) d from h2).trans c2)
  exact hadj ⟨x, g1, g2⟩

end NoRing

section NoRing2
variable {D : Type*} [Finite D] [DecidableEq D] {G : Hypermap D} {s m : D}

/-- **The merged faces stay non-adjacent after the separating flip**, when they are not
adjacent in `G` and one of them is neither of the two faces joined by the new E-link at `s`. -/
theorem FlipApart.not_adj_flip (ha : G.FlipApart s m) (hfs : G.FlipOK s) (hp : G.Plain)
    (hN1 : ¬ G.Adj (G.fb1 m) (G.fa1 m))
    (hN2 : ¬ G.CFace (G.fa1 m) (G.fa1 s)) (hN3 : ¬ G.CFace (G.fa1 m) (G.fb1 s)) :
    ¬ (G.flip s).Adj ((G.flip s).fb1 m) ((G.flip s).fa1 m) := by
  haveI : Fintype D := Fintype.ofFinite D
  rw [ha.fa1', ha.fb1']
  rintro ⟨z, h1, h2⟩
  have h2' : (G.flip s).CFace (G.edge z) (G.fa1 m) := h2
  obtain ⟨a0, a3⟩ := ha.ne_d₁ (x := G.fa1 m) (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
  obtain ⟨b0, b3⟩ := ha.ne_d₁ (x := G.fb1 m) (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
  have c1 : (G.flip s).CFace (G.fed s) (G.fb1 s) := by
    have := (G.flip s).cface_face (G.fed s); rwa [hfs.flip_face_ed] at this
  have c2 : (G.flip s).CFace s (G.fa1 s) := by
    have := (G.flip s).cface_face s; rwa [hfs.flip_face_d hp] at this
  by_cases z0 : z = s
  · subst z0
    have : (G.flip z).CFace (G.fb1 z) (G.fa1 m) := c1.symm.trans h2'
    exact hN3 ((hfs.cface_iff hp (Ne.symm hfs.h4) (Ne.symm hfs.h13) a0 a3).mp this).symm
  by_cases z3 : z = G.fed s
  · subst z3
    have he : G.edge (G.fed s) = s := hp.edge_edge s
    rw [he] at h2'
    have : (G.flip s).CFace (G.fa1 s) (G.fa1 m) := c2.symm.trans h2'
    exact hN2 ((hfs.cface_iff hp (Ne.symm hfs.h1) hfs.h7 a0 a3).mp this).symm
  have e0 : G.edge z ≠ s := fun e => z3 (edge_eq_d_of_plain hp e)
  have e3 : G.edge z ≠ G.fed s := fun e => z0 (edge_eq_ed_of_plain hp e)
  exact hN1 ⟨z, (hfs.cface_iff hp b0 b3 z0 z3).mp h1, (hfs.cface_iff hp e0 e3 a0 a3).mp h2'⟩

end NoRing2

end FourColor.Hypermap

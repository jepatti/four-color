module

public import FCT.StepNF
public import FCT.Restrict
public import FCT.Perm.Merge
public import FCT.KempeRing
public import FCT.Perm.SwapCycles

@[expose] public section

/-!
# Deleting one edge (its two faces merge)

For a plain planar map `G` and an edge `x, e x` that is not a bridge (different faces on its two
sides) and not a loop (different nodes at its ends), detach the two darts from their nodes with two
`stepNF` steps and drop them. The result `G.del x` is planar and plain, has fewer faces, is
bridgeless when no other edge has the same two faces as `x` (`hdbl`), and two kept darts on one
face of `G` stay on one face (`del_sameCycle`). This is the face-count form of contracting a
configuration edge.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function Relation

universe u

variable {D : Type u} [Finite D] [DecidableEq D] (G : Map D) (x : D)

/-- Detach `x` from its node. -/
def del1 : Map D := G.stepNF x (G.n.symm x)

/-- Then detach `e x`. -/
def del2 : Map D := (G.del1 x).stepNF (G.e x) ((G.del1 x).n.symm (G.e x))

/-- The kept darts. -/
def Keep (z : D) : Prop := z ≠ x ∧ z ≠ G.e x

instance : DecidablePred (G.Keep x) := fun z => by unfold Keep; infer_instance

variable {G x}

section Facts

variable (hp : G.Plain) (hb : ¬ G.f.SameCycle x (G.e x)) (hl : ¬ G.n.SameCycle x (G.e x))

theorem fixed_sameCycle {σ : Perm D} {a b : D} (ha : σ a = a) (h : σ.SameCycle a b) : a = b :=
  h.eq_of_left ha

include hp hb in
theorem del_b1_ne : x ≠ G.n.symm x := by
  intro h
  apply hb
  have : G.f (G.e x) = x := by rw [f_e_eq]; exact h.symm
  exact ⟨-1, by rw [zpow_neg, zpow_one, Equiv.Perm.inv_eq_iff_eq, this]⟩

theorem del1_n_x : (G.del1 x).n x = x := by
  simp [del1, stepNF_n, Perm.mul_apply]

theorem del1_f : (G.del1 x).f = swap x (G.n.symm x) * G.f := rfl
theorem del1_e : (G.del1 x).e = G.e := rfl
theorem del2_e : (G.del2 x).e = G.e := rfl
theorem del2_f : (G.del2 x).f = swap (G.e x) ((G.del1 x).n.symm (G.e x)) * (G.del1 x).f := rfl

theorem del1_back : (G.del1 x).stepNF x (G.n.symm x) = G := stepNF_stepNF _ _ _
theorem del2_back : (G.del2 x).stepNF (G.e x) ((G.del1 x).n.symm (G.e x)) = G.del1 x :=
  stepNF_stepNF _ _ _

include hp hb in
/-- `n⁻¹ x = f (e x)` is on the face of `e x`, not on the face of `x`. -/
theorem del_b1_face : ¬ G.f.SameCycle x (G.n.symm x) := by
  intro h
  apply hb
  have : G.f.SameCycle (G.e x) (G.n.symm x) := ⟨1, by simp [f_e_eq]⟩
  exact h.trans this.symm

include hp hb in
theorem del1_f_merge : (G.del1 x).f.SameCycle x (G.e x) := by
  rw [del1_f]
  refine (sameCycle_swapL_iff_join G.f x _ (del_b1_face hp hb) x (G.e x)).2 ?_
  refine Or.inr (Or.inl ⟨Perm.SameCycle.refl _ _, ?_⟩)
  exact ⟨-1, by rw [zpow_neg, zpow_one, Equiv.Perm.inv_eq_iff_eq]; simp [f_e_eq]⟩

include hp hb in
theorem del1_defect : (G.del1 x).defect = G.defect := by
  have h := defect_stepNF_ms (G.del1 x) x (G.n.symm x) (del_b1_ne hp hb)
    (fun h => del_b1_ne hp hb (fixed_sameCycle del1_n_x h)) (by
      rw [del1_f]
      exact (sameCycle_swapL_iff_join G.f x _ (del_b1_face hp hb) x _).2
        (Or.inr (Or.inl ⟨Perm.SameCycle.refl _ _, Perm.SameCycle.refl _ _⟩)))
  rw [del1_back] at h; exact h.symm

include hp hb hl in
theorem del1_n_ex : (G.del1 x).n (G.e x) = G.n (G.e x) := by
  have h1 : G.e x ≠ x := (hp x).2
  have h2 : G.e x ≠ G.n.symm x := by
    intro h; apply hl
    exact ⟨-1, by rw [zpow_neg, zpow_one, Equiv.Perm.inv_def]; exact h.symm⟩
  simp [del1, stepNF_n, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]

include hp hb hl in
theorem del_b2_ne : G.e x ≠ (G.del1 x).n.symm (G.e x) := by
  intro h
  have h' : (G.del1 x).n (G.e x) = G.e x := by
    conv_lhs => rw [h]
    exact Equiv.apply_symm_apply _ _
  rw [del1_n_ex hp hb hl] at h'
  apply hb
  have : G.f x = G.e x := by
    have := f_e_eq G (G.e x); rw [(hp x).1] at this
    rw [this]
    exact (Equiv.symm_apply_eq _).2 h'.symm
  exact ⟨1, by simp [this]⟩

include hp in
theorem del_b2_eq : (G.del1 x).n.symm (G.e x) = (G.del1 x).f x := by
  have := f_e_eq (G.del1 x) (G.e x)
  rw [del1_e, (hp x).1] at this
  exact this.symm

include hp hb in
theorem del1_f_b2 : (G.del1 x).f.SameCycle (G.e x) ((G.del1 x).n.symm (G.e x)) := by
  rw [del_b2_eq hp]
  exact (del1_f_merge hp hb).symm.trans ⟨1, by simp⟩

theorem del1_n_b2 : (G.del1 x).n.SameCycle (G.e x) ((G.del1 x).n.symm (G.e x)) :=
  ⟨-1, by rw [zpow_neg, zpow_one, Equiv.Perm.inv_def]⟩

theorem del2_n_ex : (G.del2 x).n (G.e x) = G.e x := by
  simp [del2, stepNF_n, Perm.mul_apply]

include hp hb hl in
theorem del2_n_x : (G.del2 x).n x = x := by
  have h1 : x ≠ G.e x := Ne.symm (hp x).2
  have h2 : x ≠ (G.del1 x).n.symm (G.e x) := by
    intro h
    have := congrArg (G.del1 x).n h
    rw [Equiv.apply_symm_apply, del1_n_x] at this; exact h1 this
  simp [del2, stepNF_n, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2, del1_n_x]

include hp hb hl in
theorem del2_not_conn (hP : G.Planar) :
    ¬ (G.del2 x).Conn (G.e x) ((G.del1 x).n.symm (G.e x)) := by
  intro hc
  have := defect_stepNF_ss (G.del1 x) (G.e x) _ (del_b2_ne hp hb hl) del1_n_b2 (del1_f_b2 hp hb) hc
  rw [del1_defect hp hb, (planar_iff_defect G).1 hP] at this
  omega

include hp hb hl in
theorem del2_defect (hP : G.Planar) : (G.del2 x).defect = 0 := by
  have h := defect_stepNF_mm_join (G.del2 x) (G.e x) ((G.del1 x).n.symm (G.e x))
    (fun h => del_b2_ne hp hb hl (fixed_sameCycle del2_n_ex h))
    (by rw [del2_f]; exact not_sameCycle_swapL _ (del_b2_ne hp hb hl) (del1_f_b2 hp hb))
    (del2_not_conn hp hb hl hP)
  rw [del2_back, del1_defect hp hb, (planar_iff_defect G).1 hP] at h
  exact h.symm

include hp hb hl in
theorem del2_f_x : (G.del2 x).f x = G.e x := by
  have h := (G.del2 x).nfe (G.e x)
  rw [del2_e, (hp x).1] at h
  have := congrArg (G.del2 x).n.symm h
  rw [Equiv.symm_apply_apply] at this
  rw [this]; exact (Equiv.symm_apply_eq _).2 (del2_n_ex (G := G) (x := x)).symm

include hp hb hl in
theorem del2_f_ex : (G.del2 x).f (G.e x) = x := by
  have h := (G.del2 x).nfe x
  rw [del2_e] at h
  have h2 : (G.del2 x).n.symm x = x := (Equiv.symm_apply_eq _).2 (del2_n_x hp hb hl).symm
  have := congrArg (G.del2 x).n.symm h
  rw [Equiv.symm_apply_apply] at this
  rw [this, h2]

include hp hb hl in
theorem keep_invariant : (G.del2 x).Invariant (G.Keep x) := by
  have ee : ∀ z, G.e (G.e z) = z := fun z => (hp z).1
  have einj : ∀ z w, G.e z = G.e w → z = w := fun z w h => by rw [← ee z, h, ee]
  have hx := del2_n_x hp hb hl
  have hy := del2_n_ex (G := G) (x := x)
  have fx := del2_f_x hp hb hl
  have fy := del2_f_ex hp hb hl
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · unfold Keep; rw [del2_e]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (by rw [h]), fun h => h1 (by rw [h, ee])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (einj _ _ (by rw [h, ee])), fun h => h1 (einj _ _ h)⟩
  · unfold Keep
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 (by rw [h, hx]), fun h => h2 (by rw [h, hy])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h1 ((G.del2 x).n.injective (by rw [h, hx])),
        fun h => h2 ((G.del2 x).n.injective (by rw [h, hy]))⟩
  · unfold Keep
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 (by rw [h, fx]), fun h => h1 (by rw [h, fy])⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h => h2 ((G.del2 x).f.injective (by rw [h, fy])),
        fun h => h1 ((G.del2 x).f.injective (by rw [h, fx]))⟩

/-- **The map with the edge `x` deleted.** -/
noncomputable def del : Map {z // G.Keep x z} := (G.del2 x).restrict (keep_invariant hp hb hl)

include hp hb hl in
theorem del_planar (hP : G.Planar) : (del hp hb hl).Planar := by
  rw [planar_iff_defect]
  have := (G.del2 x).defect_split (keep_invariant hp hb hl)
  rw [del2_defect hp hb hl hP] at this
  unfold del; omega

include hp hb hl in
theorem del_plain : (del hp hb hl).Plain := by
  intro z
  refine ⟨Subtype.ext ?_, fun h => (hp z.1).2 (congrArg Subtype.val h)⟩
  exact (hp z.1).1

include hp hb hl in
theorem del_faces : orbits (del hp hb hl).f < orbits G.f := by
  have h1 := ((G.del2 x).orbits_split (keep_invariant hp hb hl)).2.2
  have h2 : orbits (G.del2 x).f = orbits (G.del1 x).f + 1 := by
    rw [del2_f, orbits_eq, orbits_eq]
    exact ncyc_swapL_split _ _ _ (del_b2_ne hp hb hl) (del1_f_b2 hp hb)
  have h3 : orbits (G.del1 x).f + 1 = orbits G.f := by
    rw [del1_f, orbits_eq, orbits_eq]
    exact ncyc_swapL_merge _ _ _ (del_b1_face hp hb)
  have h4 : 0 < orbits ((G.del2 x).restrict (keep_invariant hp hb hl).compl).f := by
    have : Nonempty {z // ¬ G.Keep x z} := ⟨⟨x, fun h => h.1 rfl⟩⟩
    rw [orbits]
    have : Nonempty (Quotient (Perm.SameCycle.setoid
        ((G.del2 x).restrict (keep_invariant hp hb hl).compl).f)) :=
      ⟨Quotient.mk _ ⟨x, fun h => h.1 rfl⟩⟩
    exact Nat.card_pos
  unfold del; omega

include hp hb hl in
theorem del2_keep_sameCycle {u v : D} (hv : G.Keep x v) (h : (G.del2 x).f.SameCycle u v) :
    G.Keep x u :=
  (sameCycle_rec (G.del2 x).f (R := fun a b => (G.Keep x a ↔ G.Keep x b))
    ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩ (fun z => ((keep_invariant hp hb hl).f z).symm) h).2 hv

include hp hb hl in
/-- Two kept darts on one face of `G` are on one face after the deletion. -/
theorem del_sameCycle {z w : {z // G.Keep x z}} (h : G.f.SameCycle z.1 w.1) :
    (del hp hb hl).f.SameCycle z w := by
  set b2 := (G.del1 x).n.symm (G.e x)
  have hex : ¬ G.Keep x (G.e x) := fun h => h.2 rfl
  have h1 : (G.del1 x).f.SameCycle z.1 w.1 := by
    rw [del1_f]; exact sameCycle_swapL_of _ _ _ (del_b1_face hp hb) h
  have h2 : (G.del2 x).f.SameCycle z.1 w.1 := by
    by_cases hc : (G.del1 x).f.SameCycle (G.e x) z.1
    · have side : ∀ u : {z // G.Keep x z}, (G.del1 x).f.SameCycle (G.e x) u.1 →
          (G.del2 x).f.SameCycle b2 u.1 := by
        intro u hu
        rw [del2_f] at *
        rcases sameCycle_swapL_split_cases _ (del_b2_ne hp hb hl) (del1_f_b2 hp hb) hu with k | k
        · exact absurd (del2_keep_sameCycle hp hb hl u.2 (by rw [del2_f]; exact k)) hex
        · exact k
      exact (side z hc).symm.trans (side w (hc.trans h1))
    · refine (sameCycle_of_agree (G.del1 x).f (G.del2 x).f z.1 (fun u hu => ?_) h1)
      rw [del2_f, Perm.mul_apply]
      apply swap_apply_of_ne_of_ne
      · intro e; apply hc; rw [← e]; exact (hu.trans ⟨1, by simp⟩).symm
      · intro e; apply hc
        refine (del1_f_b2 hp hb).trans (?_ : (G.del1 x).f.SameCycle z.1 b2).symm
        have := hu.trans (⟨1, by simp⟩ : (G.del1 x).f.SameCycle u ((G.del1 x).f u))
        rw [e] at this; exact this
  exact (Perm.sameCycle_subtypePerm (h := (keep_invariant hp hb hl).f)).2 h2

end Facts

end FCT.Map

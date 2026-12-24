module

public import FCT.Delete
public import FCT.Reduce

@[expose] public section

/-!
# Deleting several edges

`delMany`: delete the edges `L` of a plain planar map one after another. If every step deletes a
non-loop, non-bridge edge of the current map and the end result is bridgeless (both stated on the
original map through `MRel`, the face relation glued along the deleted edges), then minimality
colors the result, and the coloring, read back on the original darts, is constant along faces,
proper across kept edges, and equal on the two sides of every deleted edge.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function

universe u

/-- A right split that sends `a` to itself only refines the cycles. -/
theorem sameCycle_of_mul_swap_inv {α : Type*} [Finite α] [DecidableEq α] (σ : Perm α) (a : α)
    {u w : α} (h : (σ * swap a (σ⁻¹ a)).SameCycle u w) : σ.SameCycle u w := by
  refine sameCycle_rec _ (R := σ.SameCycle) ⟨fun _ => Perm.SameCycle.refl _ _,
    fun h => h.symm, fun h1 h2 => h1.trans h2⟩ (fun z => ?_) h
  rw [Perm.mul_apply]
  by_cases h1 : z = a
  · subst h1; rw [swap_apply_left]; simpa using Perm.SameCycle.refl σ z
  by_cases h2 : z = σ⁻¹ a
  · subst h2; rw [swap_apply_right]
    exact ⟨2, by simp [pow_two]⟩
  · rw [swap_apply_of_ne_of_ne h1 h2]; exact ⟨1, by simp⟩

variable {D : Type u} [Finite D] [DecidableEq D] {G : Map D} {x : D}

section One

variable (hp : G.Plain) (hb : ¬ G.f.SameCycle x (G.e x)) (hl : ¬ G.n.SameCycle x (G.e x))

include hp hb hl in
/-- Two kept darts on one face after the first detaching step stay on one face. -/
theorem del_sameCycle1 {z w : {z // G.Keep x z}} (h1 : (G.del1 x).f.SameCycle z.1 w.1) :
    (del hp hb hl).f.SameCycle z w := by
  set b2 := (G.del1 x).n.symm (G.e x)
  have hex : ¬ G.Keep x (G.e x) := fun h => h.2 rfl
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

include hp hb hl in
/-- The two faces of the deleted edge merge. -/
theorem del_merge {z w : {z // G.Keep x z}} (hz : G.f.SameCycle z.1 x)
    (hw : G.f.SameCycle w.1 (G.e x)) : (del hp hb hl).f.SameCycle z w := by
  apply del_sameCycle1 hp hb hl
  rw [del1_f]
  have m := del1_f_merge hp hb
  rw [del1_f] at m
  exact ((sameCycle_swapL_of _ _ _ (del_b1_face hp hb) hz).trans m).trans
    (sameCycle_swapL_of _ _ _ (del_b1_face hp hb) hw).symm

include hp hb hl in
/-- Faces after the deletion come from faces before, glued along the deleted edge. -/
theorem del_f_back {z w : {z // G.Keep x z}} (h : (del hp hb hl).f.SameCycle z w) :
    G.f.SameCycle z.1 w.1 ∨ (G.f.SameCycle z.1 x ∧ G.f.SameCycle w.1 (G.e x)) ∨
      (G.f.SameCycle z.1 (G.e x) ∧ G.f.SameCycle w.1 x) := by
  have h2 : (G.del2 x).f.SameCycle z.1 w.1 :=
    (Perm.sameCycle_subtypePerm (h := (keep_invariant hp hb hl).f)).1 h
  have h1 : (G.del1 x).f.SameCycle z.1 w.1 := by
    rw [del2_f] at h2
    exact sameCycle_of_swapL_split _ _ _ (del_b2_ne hp hb hl) (del1_f_b2 hp hb) h2
  rw [del1_f] at h1
  have hb1 : G.f.SameCycle (G.n.symm x) (G.e x) :=
    Perm.SameCycle.symm (⟨1, by simp [f_e_eq]⟩ : G.f.SameCycle (G.e x) (G.n.symm x))
  rcases (sameCycle_swapL_iff_join G.f x _ (del_b1_face hp hb) _ _).1 h1 with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact Or.inl k
  · exact Or.inr (Or.inl ⟨k1, (k2.symm.trans hb1)⟩)
  · exact Or.inr (Or.inr ⟨k1.trans hb1, k2.symm⟩)

include hp hb hl in
/-- Nodes after the deletion lie in nodes before. -/
theorem del_n_back {z w : {z // G.Keep x z}} (h : (del hp hb hl).n.SameCycle z w) :
    G.n.SameCycle z.1 w.1 := by
  have h2 : (G.del2 x).n.SameCycle z.1 w.1 :=
    (Perm.sameCycle_subtypePerm (h := (keep_invariant hp hb hl).n)).1 h
  have h1 : (G.del1 x).n.SameCycle z.1 w.1 := by
    have e : (G.del2 x).n = (G.del1 x).n * swap (G.e x) ((G.del1 x).n⁻¹ (G.e x)) := rfl
    rw [e] at h2; exact sameCycle_of_mul_swap_inv _ _ h2
  have e : (G.del1 x).n = G.n * swap x (G.n⁻¹ x) := rfl
  rw [e] at h1; exact sameCycle_of_mul_swap_inv _ _ h1

end One


/-- Darts not on any deleted edge. -/
def KeptS (G : Map D) (S : D → Prop) (z : D) : Prop := ∀ y, S y → z ≠ y ∧ z ≠ G.e y

/-- Faces glued along the deleted edges `S`. -/
def MRel (G : Map D) (S : D → Prop) : D → D → Prop :=
  Relation.EqvGen (fun u w => G.f.SameCycle u w ∨ (S u ∧ w = G.e u))

/-- Each edge, in order, is neither a loop nor a bridge of the current map (stated through
`MRel` of the edges before it), and the end result is bridgeless. -/
def Vd (G : Map D) : (D → Prop) → List D → Prop
  | S, [] => ∀ z, KeptS G S z → ¬ MRel G S z (G.e z)
  | S, y :: L => KeptS G S y ∧ ¬ MRel G S y (G.e y) ∧ ¬ G.n.SameCycle y (G.e y) ∧
      Vd G (fun z => z = y ∨ S z) L

theorem mrel_of_sc {S : D → Prop} {u w : D} (h : G.f.SameCycle u w) : MRel G S u w :=
  Relation.EqvGen.rel _ _ (Or.inl h)

theorem mrel_mono {S S' : D → Prop} (hS : ∀ z, S z → S' z) {u w : D} (h : MRel G S u w) :
    MRel G S' u w := by
  induction h with
  | rel a b h => exact Relation.EqvGen.rel _ _ (h.imp id (fun h => ⟨hS _ h.1, h.2⟩))
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Later edges are kept by every earlier set. -/
theorem vd_kept {S : D → Prop} : ∀ {L : List D}, Vd G S L → ∀ y ∈ L, KeptS G S y
  | [], _, y, hy => absurd hy (by simp)
  | z :: L, h, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact fun t ht => vd_kept h.2.2.2 y hy t (Or.inr ht)

section Step

variable (hp : G.Plain) (hb : ¬ G.f.SameCycle x (G.e x)) (hl : ¬ G.n.SameCycle x (G.e x))

include hp hb hl in
theorem del_e_val (z : {z // G.Keep x z}) : ((del hp hb hl).e z).1 = G.e z.1 := rfl

include hp hb hl in
/-- The glued face relation after the deletion lies in the one before, glued also along `x`. -/
theorem mrel_back {S : D → Prop} {u w : {z // G.Keep x z}}
    (h : MRel (del hp hb hl) (fun z => S z.1) u w) : MRel G (fun z => z = x ∨ S z) u.1 w.1 := by
  induction h with
  | rel a b h =>
    rcases h with h | ⟨hs, he⟩
    · rcases del_f_back hp hb hl h with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact mrel_of_sc k
      · exact Relation.EqvGen.trans _ _ _ (mrel_of_sc k1) (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.rel _ _ (Or.inr ⟨Or.inl rfl, rfl⟩)) (mrel_of_sc k2.symm))
      · refine Relation.EqvGen.trans _ _ _ (mrel_of_sc k1) (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨Or.inl rfl, rfl⟩)))
          (mrel_of_sc k2.symm))
    · rw [he, del_e_val]
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨Or.inr hs, rfl⟩)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

include hp hb hl in
theorem kept_down {S : D → Prop} {z : {z // G.Keep x z}} (h : KeptS G (fun z => z = x ∨ S z) z.1) :
    KeptS (del hp hb hl) (fun z => S z.1) z := by
  intro y hy
  obtain ⟨h1, h2⟩ := h y.1 (Or.inr hy)
  exact ⟨fun e => h1 (congrArg Subtype.val e), fun e => h2 (by rw [← del_e_val hp hb hl y, ← e])⟩

include hp hb hl in
theorem kept_up {S : D → Prop} {z : {z // G.Keep x z}} (h : KeptS (del hp hb hl) (fun z => S z.1) z) :
    KeptS G (fun z => z = x ∨ S z) z.1 := by
  intro y hy
  by_cases hk : G.Keep x y
  · obtain ⟨h1, h2⟩ := h ⟨y, hk⟩ (hy.elim (fun e => absurd e hk.1) id)
    exact ⟨fun e => h1 (Subtype.ext e), fun e => h2 (Subtype.ext (by rw [del_e_val]; exact e))⟩
  · have hz := z.2
    unfold Keep at hk hz
    push Not at hk
    by_cases hyx : y = x
    · subst hyx; exact ⟨hz.1, hz.2⟩
    · have := hk hyx
      subst this
      exact ⟨hz.2, by rw [(hp x).1]; exact hz.1⟩

include hp hb hl in
/-- Validity passes to the map with `x` deleted. -/
theorem vd_down : ∀ (L : List D) (S : D → Prop) (hL : ∀ y ∈ L, G.Keep x y),
    Vd G (fun z => z = x ∨ S z) L → Vd (del hp hb hl) (fun z => S z.1) (L.pmap Subtype.mk hL)
  | [], S, _, h => by
    intro z hz hm
    exact h z.1 (kept_up hp hb hl hz)
      (mrel_back hp hb hl hm)
  | y :: L, S, hL, ⟨h1, h2, h3, h4⟩ => by
    refine ⟨kept_down hp hb hl (z := ⟨y, hL y (by simp)⟩) h1, fun hm => h2 (mrel_back hp hb hl hm),
      fun hn => h3 (del_n_back hp hb hl hn), ?_⟩
    have e1 : (fun z => z = y ∨ (z = x ∨ S z)) = (fun z => z = x ∨ (z = y ∨ S z)) :=
      funext fun z => propext or_left_comm
    rw [e1] at h4
    have := vd_down L (fun z => z = y ∨ S z) (fun t ht => hL t (by simp [ht])) h4
    have e2 : (fun z : {z // G.Keep x z} => z.1 = y ∨ S z.1) =
        (fun z => z = ⟨y, hL y (by simp)⟩ ∨ S z.1) :=
      funext fun z => propext (or_congr_left ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩)
    rw [e2] at this
    exact this

/-- What the deletion gives back on the original darts. -/
def DelCol (G : Map D) (L : List D) (c : D → Fin 4) : Prop :=
  (∀ u w, KeptS G (· ∈ L) u → KeptS G (· ∈ L) w → G.f.SameCycle u w → c u = c w) ∧
  (∀ z, KeptS G (· ∈ L) z → c (G.e z) ≠ c z) ∧
  (∀ y ∈ L, ∀ u w, KeptS G (· ∈ L) u → KeptS G (· ∈ L) w → G.f.SameCycle u y →
    G.f.SameCycle w (G.e y) → c u = c w)

/-- **Deleting several edges.** -/
theorem delMany {N : ℕ} (hN : ∀ (D' : Type u) [DecidableEq D'] [Finite D'] (M : Map D'),
    M.Planar → M.Plain → M.Bridgeless → orbits M.f < N → M.FourColorable) :
    ∀ (n : ℕ) (D : Type u) [DecidableEq D] [Finite D] (G : Map D) (L : List D), L.length = n →
      G.Planar → G.Plain → orbits G.f ≤ N → (L = [] → orbits G.f < N) →
      Vd G (fun _ => False) L → ∃ c, DelCol G L c := by
  intro n
  induction n with
  | zero =>
    intro D _ _ G L hL hP hp _ hlt hv
    have hL0 : L = [] := List.length_eq_zero_iff.1 hL
    subst hL0
    have hb : G.Bridgeless := fun z h => hv z (fun _ h => h.elim) (mrel_of_sc h)
    obtain ⟨κ, hκ⟩ := hN D G hP hp hb (hlt rfl)
    refine ⟨κ, fun u w _ _ h => ?_, fun z _ => (hκ z).2, fun y hy => absurd hy (by simp)⟩
    exact sameCycle_rec _ (R := fun u w => κ u = κ w) ⟨fun _ => rfl, fun h => h.symm,
      fun h1 h2 => h1.trans h2⟩ (fun z => ((hκ z).1).symm) h
  | succ n ih =>
    intro D _ _ G L hL hP hp hle _ hv
    obtain ⟨x, L', rfl⟩ : ∃ x L', L = x :: L' := by
      cases L with
      | nil => simp at hL
      | cons x L' => exact ⟨x, L', rfl⟩
    obtain ⟨-, hm0, hl, h4⟩ := hv
    have hb : ¬ G.f.SameCycle x (G.e x) := fun h => hm0 (mrel_of_sc h)
    have hK : ∀ y ∈ L', G.Keep x y := fun y hy =>
      vd_kept h4 y hy x (Or.inl rfl)
    have h4' : Vd G (fun z => z = x ∨ (fun _ : D => False) z) L' := h4
    have hv1 := vd_down hp hb hl L' (fun _ => False) hK h4'
    have hf := del_faces hp hb hl
    obtain ⟨c1, hc1, hc2, hc3⟩ := ih _ (del hp hb hl) (L'.pmap Subtype.mk hK)
      (by simp at hL; simpa using hL) (del_planar hp hb hl hP) (del_plain hp hb hl) (by omega)
      (fun _ => by omega) hv1
    -- kept darts
    have kx : ∀ {u}, KeptS G (· ∈ x :: L') u → G.Keep x u := fun h =>
      ⟨(h x (by simp)).1, (h x (by simp)).2⟩
    have k1 : ∀ {u} (h : KeptS G (· ∈ x :: L') u),
        KeptS (del hp hb hl) (· ∈ L'.pmap Subtype.mk hK) ⟨u, kx h⟩ := by
      intro u h y hy
      obtain ⟨t, ht, rfl⟩ := List.mem_pmap.1 hy
      obtain ⟨a1, a2⟩ := h t (by simp [ht])
      exact ⟨fun e => a1 (congrArg Subtype.val e),
        fun e => a2 (by have := congrArg Subtype.val e; rw [del_e_val] at this; exact this)⟩
    refine ⟨liftCol c1, fun u w hu hw h => ?_, fun z hz => ?_, fun y hy u w hu hw h1 h2 => ?_⟩
    · rw [liftCol_of c1 (kx hu), liftCol_of c1 (kx hw)]
      exact hc1 _ _ (k1 hu) (k1 hw) (del_sameCycle hp hb hl (z := ⟨u, kx hu⟩) (w := ⟨w, kx hw⟩) h)
    · have hez : G.Keep x (G.e z) := ((keep_invariant hp hb hl).e z).2 (kx hz)
      rw [liftCol_of c1 hez, liftCol_of c1 (kx hz)]
      have := hc2 _ (k1 hz)
      exact this
    · rw [liftCol_of c1 (kx hu), liftCol_of c1 (kx hw)]
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hc1 _ _ (k1 hu) (k1 hw) (del_merge hp hb hl (z := ⟨u, kx hu⟩) (w := ⟨w, kx hw⟩) h1 h2)
      · have yk := hK y hy
        have hey : G.Keep x (G.e y) := ((keep_invariant hp hb hl).e y).2 yk
        have e1 : (del hp hb hl).e ⟨y, yk⟩ = ⟨G.e y, hey⟩ := Subtype.ext (del_e_val hp hb hl _)
        refine hc3 ⟨y, yk⟩ (List.mem_pmap.2 ⟨y, hy, rfl⟩) _ _ (k1 hu) (k1 hw)
          (del_sameCycle hp hb hl (z := ⟨u, kx hu⟩) (w := ⟨y, yk⟩) h1) ?_
        rw [e1]
        exact del_sameCycle hp hb hl (z := ⟨w, kx hw⟩) (w := ⟨G.e y, hey⟩) h2

end Step

end FCT.Map

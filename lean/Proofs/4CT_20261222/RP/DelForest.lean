module

public import FCT.DelMany
public import FCT.Contract

@[expose] public section

/-!
# Deleting a forest of edges, with bridges left over

`delForest`: in a plain planar map, delete the edges of a list `L` one after another, each a
non-loop that does not yet join two glued faces. Unlike `FCT.Map.delMany` the end result need
not be bridgeless. The four color theorem for maps (`FourColorStatement`) then gives a coloring
of the original darts that is equal on any two kept darts whose faces are glued along `L`
(`MRel`), and different across every kept edge whose two faces are not glued.

The leftover bridges are dealt with once, at the end: `color_nonbridge` colors a plain planar
map so that faces are constant and every non-bridge edge has two colors, by shrinking the
bridges away (`FCT.Map.shrink`).
-/

namespace RP

open Equiv Function FCT FCT.Map

/-! ### First return keeps cycles between kept points -/

theorem frPerm_sameCycle_of {α : Type*} [Finite α] (σ : Perm α) (P : α → Prop) {x y : α}
    (hx : P x) (hy : P y) (h : σ.SameCycle x y) : (frPerm σ P).SameCycle x y := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [← hk] at hy ⊢
  clear hk h
  induction k using Nat.strong_induction_on generalizing x with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simpa using Perm.SameCycle.refl _ _
    obtain ⟨j, hj, hjx, -, hI⟩ := isFR_frPerm σ P hx
    by_cases hjk : j ≤ k
    · have e1 : (σ ^ k) x = (σ ^ (k - j)) (frPerm σ P x) := by
        rw [hjx, ← Perm.iterate_eq_pow, ← Perm.iterate_eq_pow, ← iterate_add_apply]
        congr 1; omega
      have hfx : P (frPerm σ P x) := (frPerm_mem_iff σ P x).2 hx
      rw [e1] at hy ⊢
      have hs : (frPerm σ P).SameCycle x (frPerm σ P x) := ⟨1, by simp⟩
      exact hs.trans (ih (k - j) (by omega) hfx hy)
    · exact absurd (by rwa [← Perm.iterate_eq_pow] at hy) (hI k hk0 (by omega))

/-! ### Coloring a plain planar map across its non-bridge edges -/

theorem sameCycle_coloring {E : Type} [Finite E] {M : Map E} {κ : E → Fin 4} (hκ : M.Coloring κ) {a b : E}
    (h : M.f.SameCycle a b) : κ a = κ b :=
  sameCycle_rec _ (R := fun u w => κ u = κ w) ⟨fun _ => rfl, fun h => h.symm,
    fun h1 h2 => h1.trans h2⟩ (fun z => ((hκ z).1).symm) h

theorem color_nonbridge (h4 : FourColorStatement) {D : Type} [Finite D] [DecidableEq D]
    (G : Map D) (hP : G.Planar) (hp : G.Plain) :
    ∃ c : D → Fin 4, (∀ u w, G.f.SameCycle u w → c u = c w) ∧
      (∀ z, ¬ G.f.SameCycle z (G.e z) → c (G.e z) ≠ c z) := by
  classical
  set K : D → Prop := fun z => ¬ G.f.SameCycle z (G.e z) with hKdef
  have hK : G.EClosed K := by
    intro z
    simp only [hKdef, (hp z).1]
    exact not_congr ⟨fun h => h.symm, fun h => h.symm⟩
  have hB : (G.shrink K).Bridgeless := by
    intro z h
    apply z.2
    have h1 : (frPerm G.f K).SameCycle z.1 ((G.shrink K).e z).1 :=
      (Perm.sameCycle_subtypePerm (h := (G.ctr_invariant K).f)).1 h
    rw [shrink_e G hp hK] at h1
    exact sameCycle_of_frPerm G.f K h1
  obtain ⟨κ, hκ⟩ := h4 (G.shrink K) (planar_shrink G hp hK hP) hB
  have face : ∀ a b : {z // K z}, G.f.SameCycle a.1 b.1 → κ a = κ b := by
    intro a b h
    apply sameCycle_coloring hκ
    exact (Perm.sameCycle_subtypePerm (h := (G.ctr_invariant K).f)).2
      (frPerm_sameCycle_of G.f K a.2 b.2 h)
  let c : D → Fin 4 := fun u =>
    if h : ∃ w, K w ∧ G.f.SameCycle u w then κ ⟨h.choose, h.choose_spec.1⟩ else 0
  have cK : ∀ z (hz : K z), c z = κ ⟨z, hz⟩ := by
    intro z hz
    have h : ∃ w, K w ∧ G.f.SameCycle z w := ⟨z, hz, Perm.SameCycle.refl _ _⟩
    simp only [c, dite_eq_left h]
    exact face _ _ h.choose_spec.2.symm
  refine ⟨c, fun u w h => ?_, fun z hz => ?_⟩
  · by_cases hu : ∃ t, K t ∧ G.f.SameCycle u t
    · have hw : ∃ t, K t ∧ G.f.SameCycle w t :=
        ⟨hu.choose, hu.choose_spec.1, h.symm.trans hu.choose_spec.2⟩
      simp only [c, dite_eq_left hu, dite_eq_left hw]
      exact face _ _ ((hu.choose_spec.2.symm.trans h).trans hw.choose_spec.2)
    · have hw : ¬ ∃ t, K t ∧ G.f.SameCycle w t :=
        fun ⟨t, ht, hwt⟩ => hu ⟨t, ht, h.trans hwt⟩
      simp only [c, dite_eq_right hu, dite_eq_right hw]
  · have hez : K (G.e z) := (hK z).2 hz
    rw [cK z hz, cK _ hez]
    have := (hκ ⟨z, hz⟩).2
    have e1 : (G.shrink K).e ⟨z, hz⟩ = ⟨G.e z, hez⟩ := Subtype.ext (shrink_e G hp hK _)
    rw [e1] at this
    exact this

/-! ### Validity without the end clause -/

variable {D : Type} [Finite D] [DecidableEq D]

/-- Each edge, in order, is kept so far, is not a loop, and does not join two faces already
glued by the edges before it. No condition on the end result. -/
def VdF (G : Map D) : (D → Prop) → List D → Prop
  | _, [] => True
  | S, y :: L => KeptS G S y ∧ ¬ MRel G S y (G.e y) ∧ ¬ G.n.SameCycle y (G.e y) ∧
      VdF G (fun z => z = y ∨ S z) L

theorem vdF_kept {G : Map D} {S : D → Prop} : ∀ {L : List D}, VdF G S L → ∀ y ∈ L, KeptS G S y
  | [], _, y, hy => absurd hy (by simp)
  | z :: L, h, y, hy => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · exact fun t ht => vdF_kept h.2.2.2 y hy t (Or.inr ht)

section Step

variable {G : Map D} {x : D} (hp : G.Plain) (hb : ¬ G.f.SameCycle x (G.e x))
  (hl : ¬ G.n.SameCycle x (G.e x))

include hp hb hl in
theorem vdF_down : ∀ (L : List D) (S : D → Prop) (hL : ∀ y ∈ L, G.Keep x y),
    VdF G (fun z => z = x ∨ S z) L → VdF (del hp hb hl) (fun z => S z.1) (L.pmap Subtype.mk hL)
  | [], _, _, _ => trivial
  | y :: L, S, hL, ⟨h1, h2, h3, h4⟩ => by
    refine ⟨kept_down hp hb hl (z := ⟨y, hL y (by simp)⟩) h1, fun hm => h2 (mrel_back hp hb hl hm),
      fun hn => h3 (del_n_back hp hb hl hn), ?_⟩
    have e1 : (fun z => z = y ∨ (z = x ∨ S z)) = (fun z => z = x ∨ (z = y ∨ S z)) :=
      funext fun z => propext or_left_comm
    rw [e1] at h4
    have := vdF_down L (fun z => z = y ∨ S z) (fun t ht => hL t (by simp [ht])) h4
    have e2 : (fun z : {z // G.Keep x z} => z.1 = y ∨ S z.1) =
        (fun z => z = ⟨y, hL y (by simp)⟩ ∨ S z.1) :=
      funext fun z => propext (or_congr_left ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩)
    rw [e2] at this
    exact this

include hp hb hl in
/-- Glued faces before the deletion stay glued after it, for kept darts. -/
theorem mrel_fwd {S : D → Prop} (hS : ∀ y, S y → G.Keep x y) {u w : {z // G.Keep x z}}
    (h : MRel G (fun z => z = x ∨ S z) u.1 w.1) : MRel (del hp hb hl) (fun z => S z.1) u w := by
  classical
  set R := MRel (del hp hb hl) (fun z => S z.1) with hR
  have hRe : Equivalence R := Relation.EqvGen.is_equivalence _
  -- merged face of the deleted edge
  let OnX : {z // G.Keep x z} → Prop := fun m => G.f.SameCycle m.1 x ∨ G.f.SameCycle m.1 (G.e x)
  have mergeR : ∀ a b, OnX a → OnX b → R a b := by
    intro a b ha hb'
    apply Relation.EqvGen.rel; left
    rcases ha with ha | ha <;> rcases hb' with hb' | hb'
    · exact del_sameCycle hp hb hl (ha.trans hb'.symm)
    · exact del_merge hp hb hl ha hb'
    · exact (del_merge hp hb hl hb' ha).symm
    · exact del_sameCycle hp hb hl (ha.trans hb'.symm)
  let g : D → {z // G.Keep x z} := fun a =>
    if h : G.Keep x a then ⟨a, h⟩ else if h' : ∃ m, OnX m then h'.choose else u
  have gK : ∀ a (h : G.Keep x a), g a = ⟨a, h⟩ := fun a h => by simp only [g, dite_eq_left h]
  have nk : ∀ a, ¬ G.Keep x a → a = x ∨ a = G.e x := by
    intro a h
    by_contra h'
    push Not at h'
    exact h ⟨h'.1, h'.2⟩
  have gX : ∀ a, ¬ G.Keep x a → ∀ m, OnX m → OnX (g a) := by
    intro a ha m hm
    have h' : ∃ m, OnX m := ⟨m, hm⟩
    simp only [g, dite_eq_right ha, dite_eq_left h']
    exact h'.choose_spec
  have gxx : g x = g (G.e x) := by
    have h1 : ¬ G.Keep x x := fun h => h.1 rfl
    have h2 : ¬ G.Keep x (G.e x) := fun h => h.2 rfl
    simp only [g, dite_eq_right h1, dite_eq_right h2]
  -- a kept dart on the face of x or e x
  have onx_of : ∀ a b (ha : G.Keep x a), ¬ G.Keep x b → G.f.SameCycle a b → OnX ⟨a, ha⟩ := by
    intro a b ha hb' h
    rcases nk b hb' with e | e
    · rw [e] at h; exact Or.inl h
    · rw [e] at h; exact Or.inr h
  have key : ∀ a b, MRel G (fun z => z = x ∨ S z) a b → R (g a) (g b) := by
    intro a0 b0 hab
    induction hab with
    | rel a b hr =>
      rcases hr with h | ⟨hs, he⟩
      · by_cases ha : G.Keep x a <;> by_cases hb2 : G.Keep x b
        · rw [gK a ha, gK b hb2]
          exact Relation.EqvGen.rel _ _ (Or.inl (del_sameCycle hp hb hl (z := ⟨a, ha⟩)
            (w := ⟨b, hb2⟩) h))
        · have hm := onx_of a b ha hb2 h
          rw [gK a ha]
          exact mergeR _ _ hm (gX b hb2 _ hm)
        · have hm := onx_of b a hb2 ha h.symm
          rw [gK b hb2]
          exact mergeR _ _ (gX a ha _ hm) hm
        · rcases nk a ha with e1 | e1 <;> rcases nk b hb2 with e2 | e2 <;> rw [e1, e2] <;>
            first | exact hRe.refl _ | (rw [gxx]; exact hRe.refl _)
      · subst he
        rcases hs with e1 | hs
        · rw [e1, gxx]; exact hRe.refl _
        · have ha := hS a hs
          have hea : G.Keep x (G.e a) := ((keep_invariant hp hb hl).e a).2 ha
          rw [gK a ha, gK _ hea]
          refine Relation.EqvGen.rel _ _ (Or.inr ⟨hs, ?_⟩)
          exact Subtype.ext (del_e_val hp hb hl ⟨a, ha⟩).symm
    | refl a => exact hRe.refl _
    | symm a b _ ih => exact hRe.symm ih
    | trans a b c _ _ ih1 ih2 => exact hRe.trans ih1 ih2
  have := key _ _ h
  rwa [gK _ u.2, gK _ w.2] at this

end Step

/-! ### The theorem -/

theorem mrel_congr {G : Map D} {S S' : D → Prop} (h : ∀ z, S z ↔ S' z) {u w : D} :
    MRel G S u w ↔ MRel G S' u w :=
  ⟨mrel_mono (fun z hz => (h z).1 hz), mrel_mono (fun z hz => (h z).2 hz)⟩

/-- What the deletions give back on the original darts. -/
def ForestCol (G : Map D) (L : List D) (c : D → Fin 4) : Prop :=
  (∀ u w, KeptS G (· ∈ L) u → KeptS G (· ∈ L) w → MRel G (· ∈ L) u w → c u = c w) ∧
  (∀ z, KeptS G (· ∈ L) z → ¬ MRel G (· ∈ L) z (G.e z) → c (G.e z) ≠ c z)

/-- **Deleting a forest of edges** from a plain planar map and coloring the result. -/
theorem delForest (h4 : FourColorStatement) :
    ∀ (n : ℕ) (D : Type) [DecidableEq D] [Finite D] (G : Map D) (L : List D), L.length = n →
      G.Planar → G.Plain → VdF G (fun _ => False) L → ∃ c, ForestCol G L c := by
  intro n
  induction n with
  | zero =>
    intro D _ _ G L hL hP hp _
    have hL0 : L = [] := List.length_eq_zero_iff.1 hL
    subst hL0
    obtain ⟨c, hc1, hc2⟩ := color_nonbridge h4 G hP hp
    have mr : ∀ {u w : D}, MRel G (· ∈ ([] : List D)) u w → G.f.SameCycle u w := by
      intro u w h
      induction h with
      | rel a b h =>
        rcases h with h | ⟨hs, -⟩
        · exact h
        · exact absurd hs (by simp)
      | refl a => exact Perm.SameCycle.refl _ _
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    exact ⟨c, fun u w _ _ h => hc1 u w (mr h), fun z _ hz => hc2 z (fun h => hz (mrel_of_sc h))⟩
  | succ n ih =>
    intro D _ _ G L hL hP hp hv
    obtain ⟨x, L', rfl⟩ : ∃ x L', L = x :: L' := by
      cases L with
      | nil => simp at hL
      | cons x L' => exact ⟨x, L', rfl⟩
    obtain ⟨-, hm0, hl, h4'⟩ := hv
    have hb : ¬ G.f.SameCycle x (G.e x) := fun h => hm0 (mrel_of_sc h)
    have hK : ∀ y ∈ L', G.Keep x y := fun y hy => vdF_kept h4' y hy x (Or.inl rfl)
    have h4'' : VdF G (fun z => z = x ∨ (fun _ : D => False) z) L' := h4'
    have hv1 := vdF_down hp hb hl L' (fun _ => False) hK h4''
    obtain ⟨c1, hc1, hc2⟩ := ih _ (del hp hb hl) (L'.pmap Subtype.mk hK)
      (by simp at hL; simpa using hL) (del_planar hp hb hl hP) (del_plain hp hb hl) hv1
    have kx : ∀ {u}, KeptS G (· ∈ x :: L') u → G.Keep x u := fun h =>
      ⟨(h x (by simp)).1, (h x (by simp)).2⟩
    have k1 : ∀ {u} (h : KeptS G (· ∈ x :: L') u),
        KeptS (del hp hb hl) (· ∈ L'.pmap Subtype.mk hK) ⟨u, kx h⟩ := by
      intro u h y hy
      obtain ⟨t, ht, rfl⟩ := List.mem_pmap.1 hy
      obtain ⟨a1, a2⟩ := h t (by simp [ht])
      exact ⟨fun e => a1 (congrArg Subtype.val e),
        fun e => a2 (by have := congrArg Subtype.val e; rw [del_e_val] at this; exact this)⟩
    have memP : ∀ z : {z // G.Keep x z}, z ∈ L'.pmap Subtype.mk hK ↔ z.1 ∈ L' := by
      intro z
      rw [List.mem_pmap]
      exact ⟨fun ⟨a, ha, e⟩ => e ▸ ha, fun h => ⟨z.1, h, rfl⟩⟩
    have memC : ∀ z : D, z ∈ x :: L' ↔ (z = x ∨ z ∈ L') := fun z => List.mem_cons
    refine ⟨liftCol c1, fun u w hu hw h => ?_, fun z hz hm => ?_⟩
    · rw [liftCol_of c1 (kx hu), liftCol_of c1 (kx hw)]
      apply hc1 _ _ (k1 hu) (k1 hw)
      rw [mrel_congr memP]
      exact mrel_fwd hp hb hl (S := (· ∈ L')) hK ((mrel_congr memC).1 h)
    · have hez : G.Keep x (G.e z) := ((keep_invariant hp hb hl).e z).2 (kx hz)
      rw [liftCol_of c1 hez, liftCol_of c1 (kx hz)]
      have e1 : (del hp hb hl).e ⟨z, kx hz⟩ = ⟨G.e z, hez⟩ := Subtype.ext (del_e_val hp hb hl _)
      have := hc2 _ (k1 hz) (fun hm' => hm ?_)
      · rwa [e1] at this
      rw [e1, mrel_congr memP] at hm'
      exact (mrel_congr memC).2 (mrel_back hp hb hl (S := (· ∈ L')) hm')

end RP

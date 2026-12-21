import FCT.EdgeOps
import FCT.Perm.Merge

/-!
# Kempe chains do not cross at a node

Fix a set `C` of darts (for Kempe chains: the darts whose edge has color sum `c`). The
*Kempe relation* `Kempe M C` joins `u` to `f u` (same face) and `u` to `e u` when `u ∈ C`
(across a `C`-edge). Its classes are the Kempe chains, as sets of darts.

* `faces_merge`: in a planar map, cutting every `C`-edge that separates two faces (one
  `stepFE` each: merge two faces, split one edge, Euler defect unchanged) gives a planar map
  with the same nodes whose faces are exactly the Kempe classes.
* `no_node_face`: in a planar map, two faces cannot interleave at a node: if `a, b` (on one
  face) and `c, d` (on another face) sit round one node in the order `a, c, b, d`, Euler fails.
* `kempe_no_cross`: hence two Kempe chains that interleave at a node are the same chain.
* `coloring_switch`: swapping color `k ↦ k ⊕ c` on a union of Kempe classes keeps a
  4-coloring of the faces valid.

No Jordan curve theorem, no ring indices: only cycle counting. Ours; nothing here comes from
the Lean port.
-/

namespace FCT

open Equiv Function Relation

universe u

section RightSplit

variable {α : Type u} [Finite α] [DecidableEq α]

/-- After a right split by `(a b)`, every point of the old cycle is with `a` or with `b`. -/
theorem sameCycle_swapR_split_cases (σ : Perm α) {a b z : α} (hab : a ≠ b)
    (h : σ.SameCycle a b) (hz : σ.SameCycle a z) :
    (σ * swap a b).SameCycle a z ∨ (σ * swap a b).SameCycle b z := by
  have hs := not_sameCycle_swapR_of σ a b hab h
  have e : swapR (swapR σ a b) a b = σ := by simp [swapR, mul_assoc]
  have := (sameCycle_swapR_iff_join (swapR σ a b) a b hs a z).1 (by rwa [e])
  rcases this with k | ⟨_, k2⟩ | ⟨k1, _⟩
  · exact Or.inl k
  · exact Or.inr k2
  · exact absurd k1 hs

omit [Finite α] in
/-- Left and right cuts give the same separation for points off the cut. -/
theorem sep_left_right (σ : Perm α) {a b c d : α} (hca : c ≠ a) (hcb : c ≠ b) (hda : d ≠ a)
    (hdb : d ≠ b) : (σ * swap a b).SameCycle c d ↔ (swap a b * σ).SameCycle c d := by
  have e : swap a b * σ = swap a b * (σ * swap a b) * (swap a b)⁻¹ := by
    rw [swap_inv, mul_assoc, mul_assoc, swap_mul_self, mul_one]
  rw [e, Perm.sameCycle_conj, swap_inv, swap_apply_of_ne_of_ne hca hcb,
    swap_apply_of_ne_of_ne hda hdb]

end RightSplit

namespace Map

variable {D : Type u} [DecidableEq D] [Finite D]

/-- **Two faces cannot interleave at a node of a planar map.** -/
theorem no_node_face (M : Map D) (hM : M.Planar) {a b c d : D} (hab : a ≠ b)
    (hn : M.n.SameCycle a b) (hc : M.n.SameCycle a c) (hd : M.n.SameCycle a d)
    (hf : M.f.SameCycle a b) (hcd : M.f.SameCycle c d) (hac : ¬ M.f.SameCycle a c)
    (hsep : ¬ (M.n * swap a b).SameCycle c d) : False := by
  set M1 := M.stepNF a b with hM1
  have hn1 : M1.n = M.n * swap a b := rfl
  have hf1 : M1.f = swap a b * M.f := rfl
  -- `c` and `d` stay on one face after the step
  have hcd1 : M1.f.SameCycle c d := by
    refine sameCycle_of_agree M.f M1.f c (fun z hz => ?_) hcd
    rw [hf1, Perm.mul_apply]
    apply swap_apply_of_ne_of_ne
    · intro e; apply hac
      have h0 : M.f.SameCycle z (M.f z) := (Perm.SameCycle.refl _ z).apply_right
      rw [e] at h0; exact (hz.trans h0).symm
    · intro e; apply hac
      have h0 : M.f.SameCycle z (M.f z) := (Perm.SameCycle.refl _ z).apply_right
      rw [e] at h0; exact hf.trans (hz.trans h0).symm
  -- so `a` and `b` stay connected
  have hab1 : M1.Conn a b := by
    have hcc := M1.conn_of_sameCycle_f hcd1
    rcases sameCycle_swapR_split_cases M.n hab hn hc with hc' | hc' <;>
    rcases sameCycle_swapR_split_cases M.n hab hn hd with hd' | hd'
    · exact absurd (hc'.symm.trans hd') hsep
    · rw [← hn1] at hc' hd'
      exact EqvGen.trans _ _ _ (EqvGen.trans _ _ _ (M1.conn_of_sameCycle_n hc') hcc)
        (EqvGen.symm _ _ (M1.conn_of_sameCycle_n hd'))
    · rw [← hn1] at hc' hd'
      exact EqvGen.symm _ _ (EqvGen.trans _ _ _ (EqvGen.trans _ _ _
        (M1.conn_of_sameCycle_n hc') hcc) (EqvGen.symm _ _ (M1.conn_of_sameCycle_n hd')))
    · exact absurd (hc'.symm.trans hd') hsep
  -- counting: both cycles split, components unchanged: impossible for a planar map
  have c := step_counts a b M.n M.f M.e
    (by rw [← linkRel_rot]; exact M.conn_of_sameCycle_n hn)
  have hab1' : EqvGen (linkRel (M.n * swap a b) (swap a b * M.f) M.e) a b := by
    have : linkRel (M.n * swap a b) (swap a b * M.f) M.e = M1.Link := by
      rw [← linkRel_rot]; rfl
    rw [this]; exact hab1
  have c3 := c.2.2 hab1'
  rw [← ncomp_rot M.e M.n M.f, ← ncomp_rot M.e (M.n * swap a b)] at c3
  have h1 := ncyc_swapR_split M.n a b hab hn
  have h2 := ncyc_swapL_split M.f a b hab hf
  unfold swapR at h1
  have h3 := M1.euler_le
  have h4 : orbits M.e + orbits M.n + orbits M.f = Nat.card D + 2 * M.components := hM.symm
  change ncyc M.e + ncyc (M.n * swap a b) + ncyc (swap a b * M.f) ≤
    Nat.card D + 2 * ncomp M.e (M.n * swap a b) (swap a b * M.f) at h3
  change ncyc M.e + ncyc M.n + ncyc M.f = Nat.card D + 2 * ncomp M.e M.n M.f at h4
  omega

/-- One link of a Kempe chain: along a face, or across an edge at a dart of `C`. -/
def KLink (M : Map D) (C : D → Prop) (u v : D) : Prop := v = M.f u ∨ (C u ∧ v = M.e u)

/-- The Kempe relation: same Kempe chain. -/
def Kempe (M : Map D) (C : D → Prop) : D → D → Prop := EqvGen (M.KLink C)

omit [DecidableEq D] [Finite D] in
theorem kempe_equiv (M : Map D) (C : D → Prop) : Equivalence (M.Kempe C) :=
  EqvGen.is_equivalence _

omit [DecidableEq D] in
theorem kempe_of_face (M : Map D) (C : D → Prop) {x y : D} (h : M.f.SameCycle x y) :
    M.Kempe C x y :=
  sameCycle_rec M.f (kempe_equiv M C) (fun _ => EqvGen.rel _ _ (Or.inl rfl)) h

/-- Invariant of the face-merging process (see `faces_merge`). -/
structure MergeInv (M : Map D) (C : D → Prop) (N : Map D) : Prop where
  n_eq : N.n = M.n
  planar : N.Planar
  sub : ∀ x y, N.f.SameCycle x y → M.Kempe C x y
  sup : ∀ x y, M.f.SameCycle x y → N.f.SameCycle x y
  edge : ∀ u, C u → N.e u = M.e u ∨ N.f.SameCycle u (M.e u)

/-- **Kempe chains are the faces of a planar map with the same nodes.** -/
theorem faces_merge (M : Map D) (hM : M.Planar) (hp : M.Plain) (C : D → Prop) :
    ∃ N : Map D, N.n = M.n ∧ N.Planar ∧ ∀ x y, N.f.SameCycle x y ↔ M.Kempe C x y := by
  classical
  suffices H : ∀ k (N : Map D), ncyc N.f = k → MergeInv M C N →
      ∃ N : Map D, N.n = M.n ∧ N.Planar ∧ ∀ x y, N.f.SameCycle x y ↔ M.Kempe C x y from
    H _ M rfl ⟨rfl, hM, fun x y h => kempe_of_face M C h, fun _ _ h => h, fun _ _ => Or.inl rfl⟩
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro N hk I
  by_cases hex : ∃ z, C z ∧ ¬ N.f.SameCycle z (M.e z)
  · obtain ⟨z, hCz, hzf⟩ := hex
    set w := M.e z with hw
    have hNe : N.e z = w := (I.edge z hCz).resolve_right hzf
    have hzw : z ≠ w := fun e => (hp z).2 (by rw [← hw, ← e])
    have hwz : M.e w = z := (hp z).1
    set N' := N.stepFE z w with hN'
    have hf' : N'.f = swapR N.f z w := rfl
    have he' : N'.e = swap z w * N.e := rfl
    have hjoin : ∀ x y, N'.f.SameCycle x y ↔ joinRel (Perm.SameCycle.setoid N.f) z w x y :=
      fun x y => by rw [hf']; exact sameCycle_swapR_iff_join N.f z w hzf x y
    have hzw' : N'.f.SameCycle z w := by rw [hf']; exact sameCycle_swapR_of_not N.f z w hzf
    have hplan : N'.Planar := by
      have hP := I.planar
      rw [planar_iff_defect] at hP ⊢
      rw [← hP]
      apply defect_stepFE_eq_of_merge_split N z w hzf
        (by rw [← hNe]; exact (Perm.SameCycle.refl _ z).apply_right) hzw
      exact N'.conn_of_sameCycle_f hzw'
    have hcnt : ncyc N'.f + 1 = ncyc N.f := by rw [hf']; exact ncyc_swapR_merge N.f z w hzf
    have hKzw : M.Kempe C z w := EqvGen.rel _ _ (Or.inr ⟨hCz, rfl⟩)
    refine ih (ncyc N'.f) (by omega) N' rfl ⟨I.n_eq, hplan, ?_, ?_, ?_⟩
    · intro x y h
      rcases (hjoin x y).1 h with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact I.sub x y k
      · exact (kempe_equiv M C).trans (I.sub x z k1)
          ((kempe_equiv M C).trans hKzw (I.sub w y k2))
      · exact (kempe_equiv M C).trans (I.sub x w k1)
          ((kempe_equiv M C).trans ((kempe_equiv M C).symm hKzw) (I.sub z y k2))
    · intro x y h; exact (hjoin x y).2 (Or.inl (I.sup x y h))
    · intro u hu
      by_cases huz : u = z
      · subst huz; exact Or.inr hzw'
      by_cases huw : u = w
      · subst huw; rw [hwz]; exact Or.inr hzw'.symm
      rcases I.edge u hu with h | h
      · left
        rw [he', Perm.mul_apply, h]
        apply swap_apply_of_ne_of_ne
        · intro e; apply huw; rw [hw, ← e, (hp u).1]
        · intro e; apply huz; rw [← (hp u).1, e, hwz]
      · exact Or.inr ((hjoin _ _).2 (Or.inl h))
  · push Not at hex
    refine ⟨N, I.n_eq, I.planar, fun x y => ⟨I.sub x y, fun h => ?_⟩⟩
    refine eqvGen_le (Perm.SameCycle.setoid N.f).iseqv ?_ h
    rintro u v (rfl | ⟨hu, rfl⟩)
    · exact I.sup _ _ (Perm.SameCycle.refl _ u).apply_right
    · exact hex u hu

/-- **Kempe chains do not cross.** If `a, c, b, d` sit in this cyclic order round one node
(the cut `a | b` separates `c` from `d`), and `a, b` are in one Kempe chain and `c, d` in
one Kempe chain, then it is the same chain. -/
theorem kempe_no_cross (M : Map D) (hM : M.Planar) (hp : M.Plain) (C : D → Prop)
    {a b c d : D} (hn : M.n.SameCycle a b) (hc : M.n.SameCycle a c) (hd : M.n.SameCycle a d)
    (hsep : ¬ (M.n * swap a b).SameCycle c d) (hab : M.Kempe C a b) (hcd : M.Kempe C c d) :
    M.Kempe C a c := by
  obtain ⟨N, hNn, hNp, hNf⟩ := faces_merge M hM hp C
  by_contra hac
  have hne : a ≠ b := by
    rintro rfl; apply hsep; rw [show M.n * swap a a = M.n by ext; simp]
    exact hc.symm.trans hd
  rw [← hNn] at hn hc hd hsep
  exact no_node_face N hNp hne hn hc hd ((hNf a b).2 hab) ((hNf c d).2 hcd)
    (fun h => hac ((hNf a c).1 h)) hsep

/-! ### Kempe switches -/

/-- Darts whose edge has color sum `c` (for a face coloring `κ`). -/
def CDart (M : Map D) (κ : D → Fin 4) (c : Fin 4) (z : D) : Prop := κ z ^^^ κ (M.e z) = c

/-- Swap colors by `⊕ c` on the darts of `S`. -/
def switch (κ : D → Fin 4) (c : Fin 4) (S : D → Prop) [DecidablePred S] (z : D) : Fin 4 :=
  if S z then κ z ^^^ c else κ z

theorem xor_cancel_iff : ∀ x y c : Fin 4, x ^^^ c = y ^^^ c ↔ x = y := by decide
theorem xor_eq_iff : ∀ x y c : Fin 4, x ^^^ c = y ↔ x ^^^ y = c := by decide
theorem xor_comm4 : ∀ x y : Fin 4, x ^^^ y = y ^^^ x := by decide

omit [DecidableEq D] [Finite D] in
/-- **A Kempe switch keeps a coloring.** `S` is any union of Kempe classes of color sum `c`. -/
theorem coloring_switch (M : Map D) (hp : M.Plain) {κ : D → Fin 4} (hκ : M.Coloring κ)
    (c : Fin 4) (S : D → Prop) [DecidablePred S]
    (hS : ∀ u v, M.Kempe (M.CDart κ c) u v → (S u ↔ S v)) :
    M.Coloring (switch κ c S) := by
  intro x
  have hf : S x ↔ S (M.f x) := hS _ _ (EqvGen.rel _ _ (Or.inl rfl))
  have hex : M.e (M.e x) = x := (hp x).1
  refine ⟨?_, ?_⟩
  · unfold switch; rw [(hκ x).1]; simp only [← hf]
  · have hne := (hκ x).2
    unfold switch
    by_cases h1 : S x <;> by_cases h2 : S (M.e x) <;> simp only [h1, h2, ite_true, ite_false]
    · rwa [Ne, xor_cancel_iff]
    · intro e; apply h2; rw [← hS _ _ (EqvGen.rel _ _ (Or.inr ⟨?_, rfl⟩))]; exact h1
      show κ x ^^^ κ (M.e x) = c; rw [← xor_eq_iff]; exact e.symm
    · intro e; apply h1
      have hl : M.KLink (M.CDart κ c) (M.e x) x := by
        refine Or.inr ⟨?_, hex.symm⟩
        show κ (M.e x) ^^^ κ (M.e (M.e x)) = c
        rw [hex, ← xor_eq_iff]; exact e
      exact (hS _ _ (EqvGen.rel _ _ hl)).1 h2
    · exact hne

end Map

end FCT

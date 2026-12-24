module

public import FCT.MultiRed
public import FCT.Cubic
public import FCT.AddEdge
public import FCT.StepNF
public import FCT.Faces

@[expose] public section

/-!
# Two edges exchanged at once

Take two edges `d` and `d'` of a minimal counterexample away, so that at each of them four countries meet in a point. At the first point
let the two countries that did not touch before touch along a new edge; at the second point join them to one country. The new map
has one country less, so it has a coloring, and that coloring colors the old map except across `d` and `d'`
(`swap_merge`). A configuration with a suitable pair of edges is then reducible as with a contraction (`reducible_flip`).
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function

section Perm
variable {α : Type*} [Finite α] (σ : Perm α) (P : α → Prop)

/-- Points of `P` on one cycle stay on one cycle of the first return map. -/
theorem frPerm_sameCycle {x y : α} (hx : P x) (hy : P y) (h : σ.SameCycle x y) : (frPerm σ P).SameCycle x y := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  rw [← Equiv.Perm.iterate_eq_pow] at hi
  clear h
  induction i using Nat.strong_induction_on generalizing x with
  | _ i ih =>
    obtain ⟨j, hj, he, hP, hmin⟩ := isFR_frPerm σ P hx
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · cases hi; exact .refl _ _
    · have hji : j ≤ i := by
        by_contra hc
        exact hmin i (by omega) (by omega) (hi ▸ hy)
      refine Perm.SameCycle.trans ⟨1, by simp⟩ (ih (i - j) (by omega) (x := frPerm σ P x) hP ?_)
      rw [he, ← iterate_add_apply, Nat.sub_add_cancel hji, hi]

/-- The first return after one step outside `P` -/
theorem frPerm_two {x : α} (hx : P x) (h1 : ¬ P (σ x)) (h2 : P (σ (σ x))) : frPerm σ P x = σ (σ x) :=
  frPerm_eq σ P hx ⟨2, by omega, rfl, h2, fun i hi h => by rwa [show i = 1 by omega]⟩
end Perm

variable {D : Type} [DecidableEq D] [Finite D] {G : Map D}

theorem shrink_sameCycle {K : D → Prop} {z w : {z // K z}} : (G.shrink K).f.SameCycle z w ↔ G.f.SameCycle z.1 w.1 := by
  have h := Perm.sameCycle_subtypePerm (h := (G.ctr_invariant K).f) (x := z) (y := w)
  exact ⟨fun h' => sameCycle_of_frPerm _ _ (h.1 h'), fun h' => h.2 (frPerm_sameCycle _ _ z.2 w.2 h')⟩

/-- Two countries at one node made one country -/
theorem merge_defect (a b : D) (hab : a ≠ b) (hn : G.n.SameCycle a b) (hf : ¬ G.f.SameCycle a b) : (G.stepNF a b).defect = G.defect := by
  have h := defect_stepNF_ms (G.stepNF a b) a b hab (not_sameCycle_swapR_of G.n a b hab hn)
    ((sameCycle_swapL_iff_join G.f a b hf a b).2 (.inr (.inl ⟨.refl _ _, .refl _ _⟩)))
  rw [stepNF_stepNF] at h; exact h.symm

section Two
variable {d : D} {K : D → Prop}

/-- Without the edge `d` its two ends are one node: `n (e d)`, `n⁻¹ (e d)`, `n d` follow each other. -/
theorem shrink_node (hp : G.Plain) (hc : G.Cubic) (hK : G.EClosed K) (hd : ¬ K d) (h1 : K (G.n d)) (h2 : K (G.n (G.e d)))
    (h3 : K (G.n.symm (G.e d))) :
    (G.shrink K).n ⟨_, h2⟩ = ⟨_, h3⟩ ∧ (G.shrink K).n ⟨_, h3⟩ = ⟨_, h1⟩ := by
  have key : ∀ z w : {z // K z}, frPerm G.f K (G.e w.1) = z.1 → (G.shrink K).n z = w := by
    intro z w h
    have : (G.shrink K).f ((G.shrink K).e w) = z := Subtype.ext (by rw [shrink_f, shrink_e G hp hK]; exact h)
    rw [← this, f_e']; simp
  constructor
  · refine key _ _ ?_
    have : G.f (G.e (G.n.symm (G.e d))) = G.n (G.e d) := by rw [f_e', ninv2 hc]
    rw [frPerm_eq_of_mem _ _ ((hK _).2 h3) (by rw [this]; exact h2), this]
  · refine key _ _ ?_
    have e1 : G.f (G.e (G.n d)) = d := by rw [f_e']; simp
    have e2 : G.f (G.f (G.e (G.n d))) = G.n.symm (G.e d) := by rw [e1, f_eq_n_inv_e _ hp]
    rw [frPerm_two _ _ ((hK _).2 h1) (by rw [e1]; exact hd) (by rw [e2]; exact h3), e2]
end Two

/-- **An edge exchanged and two countries joined**: a coloring of all but the edges `d` and `d'`. -/
theorem swap_merge (hP : G.Planar) (hp : G.Plain) (hb : G.Bridgeless) (hc : G.Cubic) (hnp : G.NoPinch) (hmin : G.MinBelow) {d d' : D}
    (hxy : ¬ G.f.SameCycle (G.n d) (G.n (G.e d))) (huv : ¬ G.f.SameCycle (G.n d') (G.n (G.e d')))
    (hno : ∀ z, G.f.SameCycle z (G.n d') → ¬ G.f.SameCycle (G.e z) (G.n (G.e d')))
    (hxu : ¬ G.f.SameCycle (G.n d) (G.n d')) (hxv : ¬ G.f.SameCycle (G.n d) (G.n (G.e d')))
    (hnode : ∀ a ∈ [d, G.e d], ∀ b ∈ [d', G.e d'], ¬ G.n.SameCycle a b) :
    ∃ c : D → Fin 4, (∀ u w, KeptS G (· ∈ [d, d']) u → KeptS G (· ∈ [d, d']) w → G.f.SameCycle u w → c u = c w) ∧
      (∀ z, KeptS G (· ∈ [d, d']) z → c (G.e z) ≠ c z) ∧ c (G.n d') = c (G.n (G.e d')) ∧ c (G.n d) ≠ c (G.n (G.e d)) := by
  classical
  set K := KeptS G (· ∈ [d, d']) with hKdef
  have ee := fun z => (hp z).1
  have hKi : ∀ z, K z ↔ z ≠ d ∧ z ≠ G.e d ∧ z ≠ d' ∧ z ≠ G.e d' := by
    intro z; simp [hKdef, KeptS, and_assoc]
  have hK : G.EClosed K := by
    intro z
    have h : ∀ w, (G.e z ≠ w ↔ z ≠ G.e w) := fun w => not_congr ⟨fun h => by rw [← h, ee], fun h => by rw [h, ee]⟩
    rw [hKi, hKi, h, h, h, h, ee, ee]; tauto
  have nl := fun y => no_node_loop hp hc hnp y
  have np : ∀ y, G.n y ≠ y := fun y h => hnp y (by rw [h])
  have n1 : ∀ y, G.n.SameCycle y (G.n y) := fun y => ⟨1, by simp⟩
  have n2 : ∀ y, G.n.SameCycle y (G.n.symm y) := fun y => ⟨-1, by simp⟩
  -- a dart at an end of `d` or `d'` other than these two themselves is kept
  have kn : ∀ {y z}, y ∈ [d, G.e d, d', G.e d'] → G.n.SameCycle y z → z ≠ y → K z := by
    intro y z hy h hne
    have hs : ∀ {w}, ¬ G.n.SameCycle y w → z ≠ w := fun h' e => h' (e ▸ h)
    have a1 := hnode d (by simp) d' (by simp); have a2 := hnode d (by simp) (G.e d') (by simp)
    have a3 := hnode (G.e d) (by simp) d' (by simp); have a4 := hnode (G.e d) (by simp) (G.e d') (by simp)
    rw [hKi]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ⟨hne, hs (nl _), hs a1, hs a2⟩
    · exact ⟨hs fun h => nl _ h.symm, hne, hs a3, hs a4⟩
    · exact ⟨hs fun h => a1 h.symm, hs fun h => a3 h.symm, hne, hs (nl _)⟩
    · exact ⟨hs fun h => a2 h.symm, hs fun h => a4 h.symm, hs fun h => nl _ h.symm, hne⟩
  have npi : ∀ y, G.n.symm y ≠ y := fun y h => np y (by conv_lhs => rw [← h]; simp)
  have ka := kn (y := d) (by simp) (n1 _) (np _); have kb := kn (y := G.e d) (by simp) (n1 _) (np _)
  have kt := kn (y := G.e d) (by simp) (n2 _) (npi _)
  have ka' := kn (y := d') (by simp) (n1 _) (np _); have kb' := kn (y := G.e d') (by simp) (n1 _) (np _)
  have kt' := kn (y := G.e d') (by simp) (n2 _) (npi _)
  set H := G.shrink K
  obtain ⟨s1, s2⟩ := shrink_node hp hc hK (fun h => ((hKi _).1 h).1 rfl) ka kb kt
  obtain ⟨s1', s2'⟩ := shrink_node hp hc hK (fun h => ((hKi _).1 h).2.2.1 rfl) ka' kb' kt'
  set a : {z // K z} := ⟨_, ka⟩; set b : {z // K z} := ⟨_, kb⟩; set t : {z // K z} := ⟨_, kt⟩
  set a' : {z // K z} := ⟨_, ka'⟩; set b' : {z // K z} := ⟨_, kb'⟩
  have fab' : ¬ H.f.SameCycle a' b' := fun h => huv (shrink_sameCycle.1 h)
  have nab' : a' ≠ b' := fun h => fab' (h ▸ .refl _ _)
  have sab' : H.n.SameCycle a' b' := Perm.SameCycle.symm ⟨2, by rw [show (2 : ℤ) = 1 + 1 by rfl, zpow_add]; simp only [zpow_one, Perm.mul_apply]; rw [s1', s2']⟩
  -- the second pair joined
  set M := H.stepNF a' b'
  have mP : M.Planar := by
    have := planar_shrink G hp hK hP
    rw [planar_iff_defect] at this ⊢; rw [merge_defect a' b' nab' sab' fab']; exact this
  have mp : M.Plain := plain_shrink G hp hK
  have mj := sameCycle_swapL_iff_join H.f a' b' fab'
  have mb : M.Bridgeless := by
    intro z h
    have he : (H.e z).1 = G.e z.1 := shrink_e G hp hK z
    rcases (mj _ _).1 h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact bridgeless_shrink G hp hK hb z h
    · exact hno z.1 (shrink_sameCycle.1 h1) (he ▸ (shrink_sameCycle.1 h2).symm)
    · refine hno (G.e z.1) (he ▸ (shrink_sameCycle.1 h2).symm) ?_
      rw [ee]; exact shrink_sameCycle.1 h1
  have mf : orbits M.f < orbits G.f := by
    have h1 : orbits M.f + 1 = orbits H.f := by rw [orbits_eq, orbits_eq]; exact ncyc_swapL_merge _ _ _ fab'
    have h2 : orbits H.f ≤ orbits G.f := faces_shrink_le G K
    omega
  -- the first pair with a new edge between
  have hne : ∀ {y z w w'}, y ∈ [d, G.e d] → w' ∈ [d', G.e d'] → G.n.SameCycle y z → G.n.SameCycle w' w → z ≠ w :=
    fun hy hw h1 h2 e => hnode _ hy _ hw (h1.trans (e ▸ h2.symm))
  have mn : ∀ {z : {z // K z}}, G.n.SameCycle (G.e d) z.1 → M.n z = H.n z := by
    intro z hz
    show H.n (swap a' b' z) = _
    rw [swap_apply_of_ne_of_ne]
    · exact fun e => hne (w' := d') (by simp) (by simp) hz (n1 _) (congrArg Subtype.val e)
    · exact fun e => hne (w' := G.e d') (by simp) (by simp) hz (n1 _) (congrArg Subtype.val e)
  have sab : M.n.SameCycle a b := Perm.SameCycle.symm ⟨2, by
    rw [show (2 : ℤ) = 1 + 1 by rfl, zpow_add]; simp only [zpow_one, Perm.mul_apply]
    rw [mn (z := b) (n1 _), s1, mn (z := t) (n2 _), s2]⟩
  have fab : ¬ M.f.SameCycle a b := by
    intro h
    rcases (mj _ _).1 h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hxy (shrink_sameCycle.1 h)
    · exact hxu (shrink_sameCycle.1 h1)
    · exact hxv (shrink_sameCycle.1 h1)
  have nab : a ≠ b := fun h => fab (h ▸ .refl _ _)
  obtain ⟨κ, hκ⟩ := hmin _ (splitNode M a b) (split_planar nab sab fab mP) (split_plain mp) (split_bridgeless nab mb fab)
    (by rw [split_faces nab]; exact mf)
  obtain ⟨h1, h2⟩ := split_coloring nab hκ
  have hcc : ∀ {u w}, M.f.SameCycle u w → κ (.inl u) = κ (.inl w) := fun h =>
    sameCycle_rec M.f (R := fun u w => κ (.inl u) = κ (.inl w)) ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (fun z => ((h1 z).1).symm) h
  have hv : ∀ {z} (h : K z), (fun z => if h : K z then κ (.inl ⟨z, h⟩) else 0) z = κ (.inl ⟨z, h⟩) := fun h => dite_eq_left h
  refine ⟨fun z => if h : K z then κ (.inl ⟨z, h⟩) else 0, fun u w hu hw h => ?_, fun z hz => ?_, ?_, ?_⟩
  · rw [hv hu, hv hw]; exact hcc ((mj _ _).2 (.inl (shrink_sameCycle.2 h)))
  · rw [hv hz, hv ((hK z).2 hz)]
    have := (h1 ⟨z, hz⟩).2
    rwa [show M.e ⟨z, hz⟩ = ⟨G.e z, (hK z).2 hz⟩ from Subtype.ext (shrink_e G hp hK _)] at this
  · rw [hv ka', hv kb']; exact hcc ((mj _ _).2 (.inr (.inl ⟨.refl _ _, .refl _ _⟩)))
  · rw [hv ka, hv kb]; exact h2

end FCT.Map

namespace FCT.Dred.Conf
variable (C : Conf)

/-- The two countries joined at `d'` -/
def flipRp (d' : ℕ) : List ℕ := [C.nC d', C.nC (C.eC d')]

/-- The edges `d` and `d'` may be exchanged as in `swap_merge`; `facts` are pairs of outer countries that differ; `p` numbers the two countries that meet along the new edge. -/
def flipOK (d d' : ℕ) (facts : List (ℕ × ℕ × List ℕ)) (fd : List ℕ) (p : ℕ × ℕ) : Bool :=
  let x := C.nC d; let y := C.nC (C.eC d); let u := C.nC d'; let v := C.nC (C.eC d')
  [d, d'].all (fun z => decide (z < C.m) && C.inner z) &&
  C.known [] x y && C.known [] u v && C.known [] x u && C.known [] x v && C.factsOK [] facts && C.apart (priorOf facts) u v &&
  [d, C.eC d].all (fun a => [d', C.eC d'].all fun b => a != b && C.nC a != b && C.nC (C.nC a) != b) &&
  C.mc8 [d, d'] (C.flipRp d') && C.fdOK [d, d'] fd && decide (p.1 < fd.length) && decide (p.2 < fd.length) && C.kept [d, d'] x && C.kept [d, d'] y &&
  C.sideD (C.flipRp d') (labC [0, 0] [1, 1] 2) x (get fd p.1) && C.sideD (C.flipRp d') (labC [0, 0] [1, 1] 2) y (get fd p.2)

end FCT.Dred.Conf

namespace FCT.Map
open FCT.Dred

/-- **Reducible by an exchange**: no ring word is left that a coloring with a new edge in place of `d` and the ends of `d'` joined can give. -/
theorem reducible_flip {C : Conf} (hv : C.valid = true) {d d' : ℕ} {facts : List (ℕ × ℕ × List ℕ)} {mu fd : List ℕ} {p : ℕ × ℕ} {W : List (ℕ × ℕ × ℕ)}
    (h : C.flipOK d d' facts fd p = true) (h9 : C.mc9F [d, d'] (C.flipRp d') [0, 0] [1, 1] mu fd = true)
    (h10 : C.mcW [d, d'] (C.flipRp d') [0, 0] [1, 1] fd W = true) (hd : CRedF C mu (p :: pairsOf W)) : Reducible C := by
  intro D _ _ G hG o
  have S := C.spec_of_valid hv
  have hp := hG.hp
  unfold Conf.flipOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hxs, kxy⟩, kuv⟩, kxu⟩, kxv⟩, hfa⟩, huv⟩, hn⟩, h8⟩, h11⟩, p1⟩, p2⟩, kx⟩, ky⟩, sx⟩, sy⟩ := h
  have hx := hxs
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hx
  obtain ⟨⟨hdm, hdi⟩, hdm', hdi'⟩ := hx
  have K0 : ∀ uv ∈ ([] : List (ℕ × ℕ)), ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2) := fun _ h => absurd h List.not_mem_nil
  have KN := fun {s t : ℕ} (h : C.known [] s t = true) => known_sound hp S o K0 h
  have K1 : ∀ uv ∈ Conf.priorOf facts, ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2) := by
    simpa [Conf.priorOf] using factsOK_sound hG S o facts [] (by simp) hfa
  have e1 : G.n (o.φ d) = o.φ (C.nC d) := o.hn _ hdm
  have e2 : G.n (G.e (o.φ d)) = o.φ (C.nC (C.eC d)) := by rw [o.he _ hdm hdi, o.hn _ (S.eC_lt _ hdm)]
  have e1' : G.n (o.φ d') = o.φ (C.nC d') := o.hn _ hdm'
  have e2' : G.n (G.e (o.φ d')) = o.φ (C.nC (C.eC d')) := by rw [o.he _ hdm' hdi', o.hn _ (S.eC_lt _ hdm')]
  obtain ⟨c, c1, c2, c3, c4⟩ := swap_merge (d := o.φ d) (d' := o.φ d') hG.hP hp hG.hb hG.hc hG.hn hG.hmin
    (by rw [e1, e2]; exact KN kxy) (by rw [e1', e2']; exact KN kuv)
    (by rw [e1', e2']; exact fun z h1 h2 => apart_sound hG S o K1 huv h1 h2) (by rw [e1, e1']; exact KN kxu) (by rw [e1, e2']; exact KN kxv) (by
      intro a ha b hb hs
      have mem : ∀ {z}, z < C.m → C.inner z = true → ∀ {a}, a ∈ [o.φ z, G.e (o.φ z)] → ∃ w ∈ [z, C.eC z], w < C.m ∧ a = o.φ w := by
        intro z hz hi a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl
        · exact ⟨z, by simp, hz, rfl⟩
        · exact ⟨C.eC z, by simp, S.eC_lt _ hz, o.he _ hz hi⟩
      obtain ⟨w, hw, hwm, rfl⟩ := mem hdm hdi ha
      obtain ⟨w', hw', hwm', rfl⟩ := mem hdm' hdi' hb
      have := List.all_eq_true.1 (List.all_eq_true.1 hn w hw) w' hw'
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at this
      obtain ⟨⟨h0, h1⟩, h2⟩ := this
      have hn1 := S.nC_lt _ hwm
      obtain ⟨i, hi⟩ := hs.exists_nat_pow_eq
      rcases n_cases hG.hc i (o.φ w) with h | h | h <;> rw [hi] at h
      · exact h0 (o.inj _ hwm _ hwm' h.symm)
      · rw [o.hn _ hwm] at h; exact h1 (o.inj _ hn1 _ hwm' h.symm)
      · rw [← nn_eq hG.hc, o.hn _ hwm, o.hn _ hn1] at h; exact h2 (o.inj _ (S.nC_lt _ hn1) _ hwm' h.symm))
  rw [e1', e2'] at c3; rw [e1, e2] at c4
  have H : SideCol G o [d, d'] (C.flipRp d') [0, 0] [1, 1] c := ⟨c1, c2, fun t t' ht ht' _ => by
    change t < 2 at ht; change t' < 2 at ht'
    interval_cases t <;> interval_cases t' <;> first | rfl | exact c3 | exact c3.symm⟩
  refine H.no_col hG S hxs h8 h11 hv h9 (R := p :: pairsOf W) (fun e he => ?_) hd
  rcases List.mem_cons.1 he with rfl | he
  · obtain ⟨f1, k1⟩ := H.fd_ok hG S hxs h8 h11 p1
    obtain ⟨f2, k2⟩ := H.fd_ok hG S hxs h8 h11 p2
    rw [← H.side hG S hxs h8 (S.nC_lt _ hdm) kx f1 k1 sx, ← H.side hG S hxs h8 (S.nC_lt _ (S.eC_lt _ hdm)) ky f2 k2 sy]
    exact c4
  · exact H.pair_ne hG S hxs h8 h11 h10 e he

end FCT.Map

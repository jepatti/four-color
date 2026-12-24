module

public import FCT.MultiRed

@[expose] public section

/-!
# Merged ring faces at distance four

The multi-edge validity check needs, for two faces merged into one class, that the counterexample
has no edge between them outside the contract. For two ring faces `A`, `B` with a common inner
neighbor this is `naOK` (a triangle, `tri3`). This file adds the distance-four case: inner faces
`K1`, `K2` with `A ~ K1 ~ K2 ~ B`. An edge `A ~ B` would close a ring of four faces, which has a
chord (`quad_chord`); the configuration shows that neither chord exists (every edge of `K2`
avoids `A`, every edge of `K1` avoids `B`): `no_quad`.
-/

namespace FCT.Dred.Conf

variable (C : Conf)

/-- No edge between the faces of `pu` (A) and `pv` (B): inner darts `px` in A, `y1` in K1,
`y2` in K2 with `A ~ K1 ~ K2 ~ B`, the four faces distinct, K2 not next to A, K1 not next
to B. -/
def naOK4 (prior : List (ℕ × ℕ)) (q : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let pu := q.1; let pv := q.2.1; let px := q.2.2.1; let y1 := q.2.2.2.1; let y2 := q.2.2.2.2
  decide (pu < C.m) && decide (pv < C.m) && decide (px < C.m) && decide (y1 < C.m) &&
  decide (y2 < C.m) && C.inner px && C.inner y1 && C.inner y2 &&
  C.sameF pu px && C.sameF (C.ni px) y1 && C.sameF (C.ni y1) y2 && C.sameF (C.ni y2) pv &&
  C.known prior pu y1 && C.known prior pu y2 && C.known prior pu pv &&
  C.known prior y1 y2 && C.known prior y1 pv && C.known prior y2 pv &&
  C.apart prior y2 pu && C.apart prior y1 pv

/-- Two merged countries have no kept edge between them: seen from an inner one, by a triangle, or by a ring of four. -/
def mc7Q (xs rp al be : List ℕ) (pr : List (ℕ × ℕ)) (naL : List (ℕ × ℕ × ℕ × ℕ))
    (naL4 : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  (List.range rp.length).all (fun t => (List.range rp.length).all (fun t' =>
    (t == t' || labC al be xs.length t != labC al be xs.length t' ||
    C.kernSide xs pr (get rp t) (get rp t') || C.kernSide xs pr (get rp t') (get rp t) ||
    naL.any (fun q => C.sameF q.1 (get rp t) && C.sameF q.2.1 (get rp t') &&
      C.naOK pr q.1 q.2.1 q.2.2.1 q.2.2.2)) ||
    naL4.any (fun q => C.sameF q.1 (get rp t) && C.sameF q.2.1 (get rp t') && C.naOK4 pr q)))

end FCT.Dred.Conf

namespace FCT.Map

open FCT.Dred

variable {D : Type} [DecidableEq D] [Finite D] {G : Map D} {C : Conf}

theorem naOK4_sound (hG : Good G) (S : C.Spec) (o : Occ C G) {prior : List (ℕ × ℕ)}
    (hpr : ∀ uv ∈ prior, ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2)) {q : ℕ × ℕ × ℕ × ℕ × ℕ}
    (h : C.naOK4 prior q = true) {z : D} (hz : G.f.SameCycle z (o.φ q.1))
    (hez : G.f.SameCycle (G.e z) (o.φ q.2.1)) : False := by
  have hp := hG.hp
  have KN := fun {s t : ℕ} (h : C.known prior s t = true) => known_sound hp S o hpr h
  have SF := fun {s t : ℕ} (h : C.sameF s t = true) => sameF_sound hp S o h
  obtain ⟨pu, pv, px, y1, y2⟩ := q
  unfold Conf.naOK4 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, hx⟩, h1⟩, h2⟩, ix⟩, i1⟩, i2⟩, sx⟩, s1⟩, s2⟩, s3⟩,
    k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, kA⟩, kB⟩ := h
  have ex := e_sc (G := G) (o.φ px)
  rw [phi_ni S o hx] at ex
  have e1 := e_sc (G := G) (o.φ y1)
  rw [phi_ni S o h1] at e1
  have e2 := e_sc (G := G) (o.φ y2)
  rw [phi_ni S o h2] at e2
  exact no_quad hG S o hpr (SF sx).symm (.refl _ _) (.refl _ _) hez (ex.trans (SF s1)) (e1.trans (SF s2))
    (e2.trans ((SF s3).trans hez.symm)) (by rw [(hp z).1]; exact hz.trans (SF sx)) ⟨k1, k2, k3, k4, k5, k6⟩ kA kB

section Main

theorem multi_coreFQ (hG : Good G) (o : Occ C G) (hv : C.valid = true) {xs rp al be : List ℕ}
    {facts : List (ℕ × ℕ × List ℕ)} {naL : List (ℕ × ℕ × ℕ × ℕ)} {naL4 : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {mu fd : List ℕ} {R : List (ℕ × ℕ × ℕ)}
    (c1 : C.mc1 xs rp al be = true) (c2 : C.mc2 xs rp al be = true)
    (c3 : C.factsOK [] facts = true) (c4 : C.mc4 rp (Conf.priorOf facts) = true)
    (c5 : C.mc5 xs = true) (c6 : forestOK xs al be = true)
    (c7 : C.mc7Q xs rp al be (Conf.priorOf facts) naL naL4 = true) (c8 : C.mc8 xs rp = true)
    (c9 : C.mc9F xs rp al be mu fd = true) (c10 : C.mcW xs rp al be fd R = true)
    (c11 : C.fdOK xs fd = true)
    (hd : CRedF C mu (pairsOf R)) : False := by
  have S := C.spec_of_valid hv
  have hp := hG.hp
  unfold Conf.mc1 at c1
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at c1
  obtain ⟨⟨⟨⟨⟨⟨⟨hm0, hal⟩, hbe⟩, hp0⟩, hxs⟩, hrp⟩, hal'⟩, hbe'⟩ := c1
  set m := xs.length with hmdef
  set p := rp.length with hpdef
  set y : ℕ → D := fun i => o.φ (Dred.get xs i) with hy
  set ρ : ℕ → D := fun t => o.φ (Dred.get rp t) with hρdef
  set α := Dred.get al with hαdef
  set β := Dred.get be with hβdef
  have hxi : ∀ i < m, Dred.get xs i < C.m ∧ C.inner (Dred.get xs i) = true := by
    intro i hi
    have := get_mem_all hxs hi
    simpa using this
  have hrpi : ∀ t < p, Dred.get rp t < C.m := by
    intro t ht
    have := get_mem_all hrp ht
    simpa using this
  have hαp : ∀ i < m, α i < p := by
    intro i hi
    have := get_mem_all hal' (show i < al.length by omega)
    simpa using this
  have hβp : ∀ i < m, β i < p := by
    intro i hi
    have := get_mem_all hbe' (show i < be.length by omega)
    simpa using this
  have hpr : ∀ uv ∈ Conf.priorOf facts, ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2) := by
    have := factsOK_sound hG S o facts [] (by simp) c3
    simpa [Conf.priorOf] using this
  have KN := fun {s t : ℕ} (h : C.known (Conf.priorOf facts) s t = true) =>
    known_sound hp S o hpr h
  have SF := fun {s t : ℕ} (h : C.sameF s t = true) => sameF_sound hp S o h
  unfold Conf.mc2 at c2
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at c2
  have hα : ∀ i < m, G.f.SameCycle (y i) (ρ (α i)) := fun i hi => SF (c2 i hi).1
  have hβ : ∀ i < m, G.f.SameCycle (G.e (y i)) (ρ (β i)) := by
    intro i hi
    show G.f.SameCycle (G.e (o.φ _)) _
    rw [o.he _ (hxi i hi).1 (hxi i hi).2]
    exact SF (c2 i hi).2
  have hρ : ∀ t t', t < p → t' < p → G.f.SameCycle (ρ t) (ρ t') → t = t' := by
    intro t t' ht ht' h
    unfold Conf.mc4 at c4
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq] at c4
    rcases c4 t ht t' ht' with e | e
    · exact e
    · exact absurd h (KN e)
  have hdist : ∀ i j, i < j → j < m → y j ≠ y i ∧ y j ≠ G.e (y i) := by
    intro i j hij hj
    unfold Conf.mc5 at c5
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne, ne_eq] at c5
    obtain ⟨h1, h2⟩ := c5 j hj i hij
    refine ⟨fun h => h1 (o.inj _ (hxi j hj).1 _ (hxi i (by omega)).1 h), fun h => ?_⟩
    have hi' := hxi i (by omega)
    rw [show G.e (y i) = o.φ (C.eC (Dred.get xs i)) from o.he _ hi'.1 hi'.2] at h
    exact h2 (o.inj _ (hxi j hj).1 _ (S.eC_lt _ hi'.1) h)
  have hnode : ∀ i < m, ¬ G.n.SameCycle (y i) (G.e (y i)) :=
    fun i _ => no_node_loop hp hG.hc hG.hn _
  have hfor : ∀ j < m, labN α β j (α j) ≠ labN α β j (β j) := by
    intro j hj
    unfold forestOK at c6
    simp only [List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at c6
    exact c6 j hj
  have hkept : ∀ z, KeptS G (fun z => ∃ i < m, z = y i) z → ∀ t t', t < p → t' < p →
      G.f.SameCycle z (ρ t) → G.f.SameCycle (G.e z) (ρ t') →
      labN α β m t ≠ labN α β m t' := by
    intro z hz t t' ht ht' h1 h2 hl
    unfold Conf.mc7Q at c7
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      ne_eq, List.any_eq_true, Bool.and_eq_true] at c7
    rcases c7 t ht t' ht' with ((((e | e) | e) | e) | ⟨q, -, ⟨hq1, hq2⟩, hq3⟩) |
      ⟨q4, -, ⟨h41, h42⟩, h43⟩
    · subst e; exact hG.hb z (h1.trans h2.symm)
    · exact e hl
    · exact kern_case hG S o hpr hxs e h1 hz h2
    · have hz' : KeptS G (fun z => ∃ i < m, z = y i) (G.e z) := by
        intro w hw
        obtain ⟨a1, a2⟩ := hz w hw
        exact ⟨fun h => a2 (by rw [← h, (hp z).1]), fun h => a1 (by
          have := congrArg G.e h; rwa [(hp z).1, (hp w).1] at this)⟩
      exact kern_case hG S o hpr hxs e h2 hz' (by rw [(hp z).1]; exact h1)
    · exact naOK_sound hG S o hpr hq3 z (h1.trans (SF hq1).symm) (h2.trans (SF hq2).symm)
    · exact naOK4_sound hG S o hpr h43 (h1.trans (SF h41).symm) (h2.trans (SF h42).symm)
  have hvd := vd_of_labels hG.hb m hα hβ hαp hβp hρ hdist hnode hfor hkept
  have hL' : (List.range m).map y = xs.map o.φ := List.ext_getElem (by simp only [List.length_map, List.length_range]; rfl) fun i h _ => by
    simp only [List.getElem_map, List.getElem_range, hy]; rw [get_eq (by simpa using h)]
  rw [hL'] at hvd
  obtain ⟨c, hc⟩ := delMany (N := orbits G.f)
    (fun D' _ _ M h1 h2 h3 h4 => hG.hmin D' M h1 h2 h3 h4) m D G (xs.map o.φ)
    (List.length_map _) hG.hP hp le_rfl (fun h => by have := congrArg List.length h; simp only [List.length_map, List.length_nil] at this; omega) hvd
  set L := xs.map o.φ with hL
  have hmemL : ∀ z, z ∈ L ↔ ∃ i < m, z = y i := by
    intro z; rw [← hL']; simp [eq_comm]
  have hKS : ∀ z, KeptS G (· ∈ L) z ↔ KeptS G (fun z => ∃ i < m, z = y i) z := by
    intro z
    unfold KeptS
    simp only [hmemL]
  have KP : ∀ x, x < C.m → C.kept xs x = true → KeptS G (· ∈ L) (o.φ x) :=
    fun x hx hk => (hKS _).2 (kept_phi S o hxs hx hk)
  have c8' := c8
  unfold Conf.mc8 at c8
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at c8
  have hkρ : ∀ t < p, KeptS G (· ∈ L) (ρ t) :=
    fun t ht => KP _ (hrpi t ht) (c8.1 _ (get_mem ht))
  have hkr : ∀ a < C.k, KeptS G (· ∈ L) (o.φ (C.ring a)) :=
    fun a ha => KP _ (S.ring_lt a ha) (c8.2 a ha)
  have hedge : ∀ i < m, c (ρ (α i)) = c (ρ (β i)) := by
    intro i hi
    exact hc.2.2 (y i) ((hmemL _).2 ⟨i, hi, rfl⟩) _ _ (hkρ _ (hαp i hi)) (hkρ _ (hβp i hi))
      (hα i hi).symm (hβ i hi).symm
  have hcls : ∀ j ≤ m, ∀ t t', t < p → t' < p → labN α β j t = labN α β j t' →
      c (ρ t) = c (ρ t') := by
    intro j
    induction j with
    | zero => intro _ t t' _ _ h; simp only [labN] at h; subst h; rfl
    | succ j ih =>
      intro hj t t' ht ht' h
      have ih' := ih (by omega)
      have hab := hedge j (by omega)
      have hA := hαp j (by omega)
      have hB := hβp j (by omega)
      simp only [labN] at h
      by_cases h1 : labN α β j t = labN α β j (β j) <;>
        by_cases h2 : labN α β j t' = labN α β j (β j) <;> simp only [h1, h2, ↓reduceIte] at h
      · exact (ih' _ _ ht hB h1).trans (ih' _ _ ht' hB h2).symm
      · exact (ih' _ _ ht hB h1).trans (hab.symm.trans (ih' _ _ hA ht' h))
      · exact (ih' _ _ ht hA h).trans (hab.trans (ih' _ _ ht' hB h2).symm)
      · exact ih' _ _ ht ht' h
  have H : SideCol G o xs rp al be c := ⟨hc.1, hc.2.1, fun t t' => hcls m le_rfl t t'⟩
  exact H.no_col hG S hxs c8' c11 hv c9 (H.pair_ne hG S hxs c8' c11 c10) hd

end Main

/-- **Multi-edge contract certificate with merged faces and distance-four witnesses ⇒
reducible.** -/
theorem multi_reducibleFQ {C : Conf} (hv : C.valid = true) {xs rp al be : List ℕ}
    {facts : List (ℕ × ℕ × List ℕ)} {naL : List (ℕ × ℕ × ℕ × ℕ)}
    {naL4 : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {mu fd : List ℕ} {R : List (ℕ × ℕ × ℕ)}
    (c1 : C.mc1 xs rp al be = true) (c2 : C.mc2 xs rp al be = true)
    (c3 : C.factsOK [] facts = true) (c4 : C.mc4 rp (Conf.priorOf facts) = true)
    (c5 : C.mc5 xs = true) (c6 : forestOK xs al be = true)
    (c7 : C.mc7Q xs rp al be (Conf.priorOf facts) naL naL4 = true) (c8 : C.mc8 xs rp = true)
    (c9 : C.mc9F xs rp al be mu fd = true) (c10 : C.mcW xs rp al be fd R = true)
    (c11 : C.fdOK xs fd = true) (hd : CRedF C mu (pairsOf R)) : Reducible C :=
  fun _ _ _ _ hG o => multi_coreFQ hG o hv c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 hd

end FCT.Map

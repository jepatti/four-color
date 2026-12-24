module

public import FCT.Flip
public import Fam.Reducible

@[expose] public section

/-!
# Contracting a sparse set of edges and joining two more countries

`X` is a sparse set of edges of a minimal counterexample and `d` a further edge. Its two sides are pulled apart, so that the countries
`n d` and `n (e d)` at its two ends become one. If the country `n (e d)` lies at no edge of `X`, and shares no other edge
with a country glued to `n d`, then the map has a coloring that is equal across `X`, equal on these two countries, and different across
all edges other than those of `X` and `d` (`join_col`).
-/

namespace FCT.Map

open Equiv Function

variable {D : Type} [DecidableEq D] [Finite D] {G : Map D}

section
variable (hG : Good G) {d : D}

/-- all edges but `d` -/
def But (G : Map D) (d z : D) : Prop := z ≠ d ∧ z ≠ G.e d

include hG
omit [DecidableEq D] [Finite D] in
theorem but_closed : G.EClosed (But G d) := by
  intro z
  have h : ∀ w, (G.e z ≠ w ↔ z ≠ G.e w) := fun w => not_congr ⟨fun h => by rw [← h, ee' hG], fun h => by rw [h, ee' hG]⟩
  rw [But, But, h, h, ee' hG]; tauto

/-- the nodes at the ends of `d` become one, the others stay -/
theorem shrink_n_back {z w : {z // But G d z}} (h : (G.shrink (But G d)).n.SameCycle z w) :
    G.n.SameCycle z.1 w.1 ∨ ((G.n.SameCycle d z.1 ∨ G.n.SameCycle (G.e d) z.1) ∧ (G.n.SameCycle d w.1 ∨ G.n.SameCycle (G.e d) w.1)) := by
  have hp := hG.hp
  have hK := but_closed hG (d := d)
  refine sameCycle_rec _ (R := fun z w : {z // But G d z} => G.n.SameCycle z.1 w.1 ∨
    ((G.n.SameCycle d z.1 ∨ G.n.SameCycle (G.e d) z.1) ∧ (G.n.SameCycle d w.1 ∨ G.n.SameCycle (G.e d) w.1)))
    ⟨fun _ => .inl (.refl _ _), fun h => ?_, fun h1 h2 => ?_⟩ (fun z => ?_) h
  · rcases h with h | ⟨h, h'⟩
    · exact .inl h.symm
    · exact .inr ⟨h', h⟩
  · rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · exact .inl (h1.trans h2)
    · exact .inr ⟨h2.imp (·.trans h1.symm) (·.trans h1.symm), h2'⟩
    · exact .inr ⟨h1, h1'.imp (·.trans h2) (·.trans h2)⟩
    · exact .inr ⟨h1, h2'⟩
  · by_cases hz : But G d (G.n z.1)
    · left
      have : (G.shrink (But G d)).n z = ⟨_, hz⟩ := by
        have h : (G.shrink (But G d)).f ((G.shrink (But G d)).e ⟨_, hz⟩) = z := Subtype.ext (by
          rw [shrink_f, shrink_e G hp hK]
          have e1 : G.f (G.e (G.n z.1)) = z.1 := by rw [f_e']; simp
          rw [frPerm_eq_of_mem _ _ ((hK _).2 hz) (by rw [e1]; exact z.2), e1])
        conv_lhs => rw [← h, f_e']
        simp
      rw [this]; exact ⟨1, by simp⟩
    · right
      have np : ∀ y, G.n y ≠ y := fun y h => hG.hn y (by rw [h])
      have s1 : ∀ y, G.n.SameCycle y (G.n y) := fun y => ⟨1, by simp⟩
      have nl := fun y => no_node_loop hp hG.hc hG.hn y
      have hN : G.n z.1 = d ∨ G.n z.1 = G.e d := by
        by_contra h; push Not at h; exact hz h
      -- the node at the other end of the edge `x`
      have key : ∀ x, G.n z.1 = x → But G d x = But G d (G.e x) → ¬ But G d x → (∀ t, But G d t ↔ t ≠ x ∧ t ≠ G.e x) →
          G.n.SameCycle x z.1 ∧ G.n.SameCycle (G.e x) ((G.shrink (But G d)).n z).1 := by
        intro x hx _ hx' ht
        have hzx : z.1 = G.n.symm x := by rw [← hx]; simp
        have k1 : But G d (G.n (G.e x)) := (ht _).2 ⟨fun h => nl x (by have := s1 (G.e x); rw [h] at this; exact this.symm), np _⟩
        have k2 : But G d (G.n x) := (ht _).2 ⟨np _, fun h => nl x (by have := s1 x; rwa [h] at this)⟩
        have k3 : But G d (G.n.symm x) := hzx ▸ z.2
        have := (shrink_node hp hG.hc hK (d := G.e x) (fun h => hx' (by rw [ht] at h; exact absurd rfl h.2)) k1 (by rw [ee' hG]; exact k2)
          (by rw [ee' hG]; exact k3)).2
        have hz' : z = ⟨G.n.symm (G.e (G.e x)), by rw [ee' hG]; exact k3⟩ := Subtype.ext (by show z.1 = G.n.symm (G.e (G.e x)); rw [ee' hG]; exact hzx)
        refine ⟨by rw [← hx]; exact (s1 _).symm, ?_⟩
        rw [hz', this]; exact s1 _
      rcases hN with h | h
      · obtain ⟨a, b⟩ := key d h (propext (by simp [But])) (by simp [But]) (fun t => Iff.rfl)
        exact ⟨.inl a, .inr b⟩
      · obtain ⟨a, b⟩ := key (G.e d) h (propext (by simp [But, ee' hG])) (by simp [But]) (fun t => by rw [But, ee' hG]; exact and_comm)
        rw [ee' hG] at b
        exact ⟨.inr a, .inl b⟩

variable {X : D → Prop} (hX : Sparse G X)
include hX

/-- **Contraction with two countries joined** -/
theorem join_col {L : List D} (hL : ∀ y, X y ↔ y ∈ L ∨ G.e y ∈ L) (hd : L.Pairwise (fun a b => b ≠ a ∧ b ≠ G.e a))
    (hab : ¬ G.f.SameCycle (G.n d) (G.n (G.e d))) (nod : ∀ y, X y → ¬ G.n.SameCycle d y ∧ ¬ G.n.SameCycle (G.e d) y)
    (iso : ∀ y, X y → ¬ G.f.SameCycle y (G.n (G.e d)))
    (far : ∀ z, ¬ X z → z ≠ d → z ≠ G.e d → G.f.SameCycle (G.e z) (G.n (G.e d)) → ¬ MRel G X z (G.n d)) :
    ∃ c : D → Fin 4, (∀ y, c (G.f y) = c y) ∧ (∀ y, ¬ X y → y ≠ d → y ≠ G.e d → c (G.e y) ≠ c y) ∧ (∀ y, X y → c (G.e y) = c y) ∧
      c (G.n d) = c (G.n (G.e d)) := by
  classical
  have hp := hG.hp
  have hK := but_closed hG (d := d)
  have np : ∀ y, G.n y ≠ y := fun y h => hG.hn y (by rw [h])
  have s1 : ∀ y, G.n.SameCycle y (G.n y) := fun y => ⟨1, by simp⟩
  have nl := fun y => no_node_loop hp hG.hc hG.hn y
  have nl' : ¬ G.n.SameCycle (G.e d) d := fun h => nl d h.symm
  have ka : But G d (G.n d) := ⟨np _, fun h => nl d (by have := s1 d; rwa [h] at this)⟩
  have kb : But G d (G.n (G.e d)) := ⟨fun h => nl' (by have := s1 (G.e d); rwa [h] at this), np _⟩
  have npi : ∀ y, G.n.symm y ≠ y := fun y h => np y (by conv_lhs => rw [← h]; simp)
  have s2 : ∀ y, G.n.SameCycle y (G.n.symm y) := fun y => ⟨-1, by simp⟩
  have kt : But G d (G.n.symm (G.e d)) := ⟨fun h => nl' (by have := s2 (G.e d); rwa [h] at this), npi _⟩
  have kX : ∀ y, X y → But G d y := fun y hy => ⟨fun h => (nod y hy).1 (h ▸ .refl _ _), fun h => (nod y hy).2 (h ▸ .refl _ _)⟩
  set H := G.shrink (But G d) with hH
  obtain ⟨t1, t2⟩ := shrink_node hp hG.hc hK (fun h => h.1 rfl) ka kb kt
  set a : {z // But G d z} := ⟨_, ka⟩
  set b : {z // But G d z} := ⟨_, kb⟩
  have fab : ¬ H.f.SameCycle a b := fun h => hab (shrink_sameCycle.1 h)
  have nab : a ≠ b := fun h => fab (h ▸ .refl _ _)
  have sab : H.n.SameCycle a b := Perm.SameCycle.symm ⟨2, by
    rw [show (2 : ℤ) = 1 + 1 by rfl, zpow_add]; simp only [zpow_one, Perm.mul_apply]; rw [t1, t2]⟩
  set M := H.stepNF a b with hM
  have mP : M.Planar := by
    have := planar_shrink G hp hK hG.hP
    rw [planar_iff_defect] at this ⊢; rw [merge_defect a b nab sab fab]; exact this
  have mp : M.Plain := plain_shrink G hp hK
  have me : ∀ z, (M.e z).1 = G.e z.1 := fun z => shrink_e G hp hK z
  have mj := sameCycle_swapL_iff_join H.f a b fab
  have mf : orbits M.f < orbits G.f := by
    have h1 : orbits M.f + 1 = orbits H.f := by rw [orbits_eq, orbits_eq]; exact ncyc_swapL_merge _ _ _ fab
    have h2 : orbits H.f ≤ orbits G.f := faces_shrink_le G _
    omega
  have mn : ∀ {z w}, M.n.SameCycle z w → H.n.SameCycle z w := fun h =>
    sameCycle_rec _ (R := H.n.SameCycle) ⟨fun _ => .refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ (fun z => by
      have st : ∀ y, H.n.SameCycle y (H.n y) := fun y => ⟨1, by simp⟩
      show H.n.SameCycle z (H.n (swap a b z))
      by_cases h1 : z = a
      · subst h1; rw [swap_apply_left]; exact sab.trans (st _)
      by_cases h2 : z = b
      · subst h2; rw [swap_apply_right]; exact sab.symm.trans (st _)
      · rw [swap_apply_of_ne_of_ne h1 h2]; exact st _) h
  -- what is glued in the new map
  have glue : ∀ {S : D → Prop} {u w : {z // But G d z}}, MRel M (fun z => S z.1) u w → MRel G S u.1 w.1 ∨
      (MRel G S u.1 (G.n d) ∧ MRel G S w.1 (G.n (G.e d))) ∨ (MRel G S u.1 (G.n (G.e d)) ∧ MRel G S w.1 (G.n d)) := by
    intro S u w h
    have T := fun {x y z : D} (h1 : MRel G S x y) (h2 : MRel G S y z) => (Relation.EqvGen.trans _ _ _ h1 h2 : MRel G S x z)
    have Y := fun {x y : D} (h1 : MRel G S x y) => (Relation.EqvGen.symm _ _ h1 : MRel G S y x)
    induction h with
    | rel u w h =>
      rcases h with h | ⟨h, rfl⟩
      · rcases (mj _ _).1 h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl (mrel_of_sc (shrink_sameCycle.1 h))
        · exact .inr (.inl ⟨mrel_of_sc (shrink_sameCycle.1 h1), mrel_of_sc (shrink_sameCycle.1 h2).symm⟩)
        · exact .inr (.inr ⟨mrel_of_sc (shrink_sameCycle.1 h1), mrel_of_sc (shrink_sameCycle.1 h2).symm⟩)
      · exact .inl (.rel _ _ (.inr ⟨h, me _⟩))
    | refl => exact .inl (.refl _)
    | symm u w _ ih =>
      rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact .inl (Y h)
      · exact .inr (.inr ⟨h', h⟩)
      · exact .inr (.inl ⟨h', h⟩)
    | trans u v w _ _ i1 i2 =>
      rcases i1 with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases i2 with k | ⟨k, k'⟩ | ⟨k, k'⟩
      · exact .inl (T h k)
      · exact .inr (.inl ⟨T h k, k'⟩)
      · exact .inr (.inr ⟨T h k, k'⟩)
      · exact .inr (.inl ⟨h, T (Y k) h'⟩)
      · exact .inr (.inl ⟨h, k'⟩)
      · exact .inl (T h (Y k'))
      · exact .inr (.inr ⟨h, T (Y k) h'⟩)
      · exact .inl (T h (Y k'))
      · exact .inr (.inr ⟨h, k'⟩)
  -- the second country is glued to nothing in the old map
  have alone : ∀ {S : D → Prop} {z : D}, (∀ y, S y → X y) → MRel G S z (G.n (G.e d)) → G.f.SameCycle z (G.n (G.e d)) := by
    intro S z hS h
    rcases walk_of_mrel hp (X := X) hS hX.edge h with h | ⟨r, u, hr, w, -, h⟩
    · exact h
    · exact (iso _ (hX.edge _ (w.1 _ (by omega))) h).elim
  have ng : ∀ (S : D → Prop), (∀ y, S y → X y) → ∀ z : {z // But G d z}, KeptS M (fun z => S z.1) z → ¬ MRel M (fun z => S z.1) z (M.e z) := by
    intro S hS z hz h
    have hk : KeptS G S z.1 := fun y hy => by
      obtain ⟨h1, h2⟩ := hz ⟨y, kX y (hS y hy)⟩ hy
      exact ⟨fun e => h1 (Subtype.ext e), fun e => h2 (Subtype.ext (by rw [me]; exact e))⟩
    rcases glue h with h | ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [me] at h; exact not_glued hG hX hS hk h
    · have h2 := alone hS h'
      rw [me] at h2
      exact far _ (fun hx => iso _ (hX.edge _ hx) h2) z.2.1 z.2.2 h2 (mrel_mono hS h)
    · have h2 := alone hS h
      have h3 := (M.e z).2
      rw [me] at h' h3
      exact far _ (fun hx => iso _ (by have := hX.edge _ hx; rwa [ee' hG] at this) h2) h3.1 h3.2 (by rw [ee' hG]; exact h2) (mrel_mono hS h')
  have vd : ∀ (L : List D) (hK : ∀ y ∈ L, But G d y) (S : D → Prop), (∀ y ∈ L, X y) → (∀ y, S y → X y) → (∀ y ∈ L, KeptS G S y) →
      L.Pairwise (fun a b => b ≠ a ∧ b ≠ G.e a) → Vd M (fun z => S z.1) (L.pmap Subtype.mk hK) := by
    intro L
    induction L with
    | nil => intro _ S _ hS _ _ z hz; exact ng S hS z hz
    | cons y L ih =>
      intro hK S hL hS hk hd
      rw [List.pairwise_cons] at hd
      have hy : KeptS M (fun z => S z.1) ⟨y, hK y List.mem_cons_self⟩ := fun t ht => by
        obtain ⟨h1, h2⟩ := hk y List.mem_cons_self _ ht
        exact ⟨fun e => h1 (congrArg Subtype.val e), fun e => h2 (by have := congrArg Subtype.val e; rwa [me] at this)⟩
      refine ⟨hy, ng S hS _ hy, fun h => ?_, ?_⟩
      · rcases shrink_n_back hG (mn h) with h | ⟨h, -⟩
        · rw [me] at h; exact nl _ h
        · exact h.elim (nod y (hL _ List.mem_cons_self)).1 (nod y (hL _ List.mem_cons_self)).2
      · have := ih (fun z hz => hK z (List.mem_cons_of_mem _ hz)) (fun z => z = y ∨ S z) (fun z hz => hL z (List.mem_cons_of_mem _ hz))
          (by rintro z (rfl | h); exacts [hL _ List.mem_cons_self, hS _ h])
          (by
            rintro z hz t (rfl | h)
            · exact hd.1 z hz
            · exact hk z (List.mem_cons_of_mem _ hz) t h) hd.2
        have e2 : (fun z : {z // But G d z} => z.1 = y ∨ S z.1) = (fun z => z = ⟨y, hK y List.mem_cons_self⟩ ∨ S z.1) :=
          funext fun z => propext (or_congr_left ⟨fun h => Subtype.ext h, fun h => by rw [h]⟩)
        rw [e2] at this; exact this
  have hLX : ∀ y ∈ L, X y := fun y hy => (hL y).2 (.inl hy)
  have hLK : ∀ y ∈ L, But G d y := fun y hy => kX y (hLX y hy)
  obtain ⟨κ, h1, h2, h3⟩ := delMany (N := orbits G.f) hG.hmin _ _ M (L.pmap Subtype.mk hLK) rfl mP mp mf.le (fun _ => mf)
    (vd L hLK (fun _ => False) hLX (fun _ h => h.elim) (fun _ _ _ h => h.elim) hd)
  -- read back on the old map
  have kp : ∀ y (h : But G d y), ¬ X y → KeptS M (· ∈ L.pmap Subtype.mk hLK) ⟨y, h⟩ := by
    intro y h hy t ht
    obtain ⟨t, ht2, rfl⟩ := List.mem_pmap.1 ht
    refine ⟨fun e => hy (by have h0 : y = t := congrArg Subtype.val e; rw [h0]; exact hLX _ ht2), fun e => hy ?_⟩
    have h' : y = G.e t := (congrArg Subtype.val e).trans (me _)
    exact h' ▸ hX.edge _ (hLX _ ht2)
  let W : D → Prop := fun y => X y ∨ ¬ But G d y
  have nW : ∀ y, W y → ¬ W (G.n y) := by
    have hh : ∀ y, ¬ But G d y → y = d ∨ y = G.e d := fun y h => by by_contra h'; push Not at h'; exact h h'
    rintro y (hy | hy) (h | h)
    · exact hX.node _ hy h
    · rcases hh _ h with h | h
      · exact (nod y hy).1 (by rw [← h]; exact (s1 _).symm)
      · exact (nod y hy).2 (by rw [← h]; exact (s1 _).symm)
    · rcases hh _ hy with rfl | rfl
      · exact (nod _ h).1 (s1 _)
      · exact (nod _ h).2 (s1 _)
    · rcases hh _ hy with rfl | rfl
      · exact h ka
      · exact h kb
  have eW : ∀ y, W y → W (G.e y) := fun y h => h.imp (hX.edge _) fun h h' => h ((hK _).1 h')
  have nx : ∀ y, W y → ¬ W (G.f y) := by
    intro y hy h
    have hf : G.n (G.f y) = G.e y := by
      have := f_e' (G := G) (G.e y)
      rw [ee' hG] at this; rw [this, apply_symm_apply]
    exact nW _ h (hf ▸ eW _ hy)
  have fc : ∀ y, G.f.SameCycle y (G.f y) := sc_f
  have wb : ∀ {y}, ¬ W y → But G d y := fun h => by by_contra h'; exact h (.inr h')
  let c : D → Fin 4 := fun z => if h : But G d z then κ ⟨z, h⟩ else 0
  have hv : ∀ {z} (h : But G d z), c z = κ ⟨z, h⟩ := fun h => dite_eq_left h
  let c' : D → Fin 4 := fun y => if W y then c (G.f y) else c y
  have fcol : ∀ y z, G.f.SameCycle y z → ¬ W y → ¬ W z → c y = c z := fun y z h hy hz => by
    rw [hv (wb hy), hv (wb hz)]
    exact h1 _ _ (kp _ _ fun h => hy (.inl h)) (kp _ _ fun h => hz (.inl h)) ((mj _ _).2 (.inl (shrink_sameCycle.2 h)))
  have key : ∀ y z, G.f.SameCycle y z → ¬ W z → c' y = c z := by
    intro y z h hz
    by_cases hy : W y
    · simp only [c', ite_eq_left hy]; exact fcol _ _ ((fc y).symm.trans h) (nx _ hy) hz
    · simp only [c', ite_eq_right hy]; exact fcol _ _ h hy hz
  have rep : ∀ y, ∃ z, G.f.SameCycle y z ∧ ¬ W z := fun y => by
    by_cases hy : W y
    · exact ⟨_, fc y, nx _ hy⟩
    · exact ⟨y, .refl _ _, hy⟩
  refine ⟨c', fun y => ?_, fun y hy hy1 hy2 => ?_, fun y hy => ?_, ?_⟩
  · obtain ⟨z, a, b⟩ := rep y
    rw [key _ _ a b, key _ _ ((fc y).symm.trans a) b]
  · have hy' : ¬ W y := not_or.2 ⟨hy, not_not.2 ⟨hy1, hy2⟩⟩
    have hy'' : ¬ W (G.e y) := fun h => hy' (by have := eW _ h; rwa [ee' hG] at this)
    rw [key _ _ (.refl _ _) hy', key _ _ (.refl _ _) hy'', hv (wb hy'), hv (wb hy'')]
    have := h2 ⟨y, wb hy'⟩ (kp _ _ hy)
    rwa [show M.e ⟨y, wb hy'⟩ = ⟨G.e y, wb hy''⟩ from Subtype.ext (me _)] at this
  · have sm : ∀ {u w : {z // But G d z}}, G.f.SameCycle u.1 w.1 → M.f.SameCycle u w := fun h => (mj _ _).2 (.inl (shrink_sameCycle.2 h))
    obtain ⟨z, a, b⟩ := rep y
    obtain ⟨z', a', b'⟩ := rep (G.e y)
    rw [key _ _ a b, key _ _ a' b', hv (wb b), hv (wb b')]
    have kz := kp z (wb b) fun h => b (.inl h)
    have kz' := kp z' (wb b') fun h => b' (.inl h)
    rcases (hL y).1 hy with h | h
    · exact (h3 ⟨y, hLK y h⟩ (List.mem_pmap.2 ⟨y, h, rfl⟩) _ _ kz kz' (sm a.symm) (sm (by rw [me]; exact a'.symm))).symm
    · exact h3 ⟨G.e y, hLK _ h⟩ (List.mem_pmap.2 ⟨_, h, rfl⟩) _ _ kz' kz (sm a'.symm) (sm (by rw [me, ee' hG]; exact a.symm))
  · have na : ¬ W (G.n d) := nW _ (.inr fun h => h.1 rfl)
    have nb : ¬ W (G.n (G.e d)) := nW _ (.inr fun h => h.2 rfl)
    rw [key _ _ (.refl _ _) na, key _ _ (.refl _ _) nb, hv ka, hv kb]
    exact h1 _ _ (kp _ _ fun h => na (.inl h)) (kp _ _ fun h => nb (.inl h)) ((mj _ _).2 (.inr (.inl ⟨.refl _ _, .refl _ _⟩)))

end
end FCT.Map

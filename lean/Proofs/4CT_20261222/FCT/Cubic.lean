module

public import FCT.Pinch
public import FCT.AddEdge
public import FCT.Faces

@[expose] public section

/-!
# Making a face-minimal counterexample cubic

`bad M` counts darts with `n³ z ≠ z` (darts at nodes of degree 2 or ≥ 4). With the number of faces
fixed, a degree-2 node is smoothed (`shrink` away one of its edges) and a node of degree ≥ 4 is
split by a new edge (`splitNode a (n² a)`), unless a face passes twice through it (pinch lemma).
Both keep the faces, lift colorings back, and lower `bad`. So a planar plain bridgeless map is
colorable as soon as no `Good` map exists (`colorable_of_noGood`).
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function Relation

universe u

variable {D : Type u} [DecidableEq D] [Finite D]

namespace Map

variable {G : Map D}

/-- Darts not on a node of degree 1 or 3. -/
def Bad (M : Map D) (z : D) : Prop := M.n (M.n (M.n z)) ≠ z

/-- The number of darts at nodes of degree 2 or at least 4 (degree 1 is excluded by bridges). -/
noncomputable def bad (M : Map D) : ℕ := Nat.card {z // M.Bad z}

theorem faces_shrink_le (M : Map D) (K : D → Prop) [DecidablePred K] : orbits (M.shrink K).f ≤ orbits M.f := by
  classical
  have : Fintype D := Fintype.ofFinite D
  rcases isEmpty_or_nonempty D with hD | ⟨⟨z⟩⟩
  · have : orbits (M.shrink K).f = 0 := by
      unfold orbits; have : IsEmpty {x // K x} := ⟨fun x => hD.elim x.1⟩
      rw [Nat.card_eq_zero]; left; exact ⟨fun q => Quotient.inductionOn q fun x => hD.elim x.1⟩
    omega
  set S : Finset D := Finset.univ.filter (fun y => ¬ K y)
  have hKS : (fun y => y ∉ S) = K := by funext y; simp [S]
  have h1 := (ncyc_frPerm_finset M.f z S).1
  rw [hKS] at h1
  have hinv : ∀ x, K (frPerm M.f K x) ↔ K x := frPerm_mem_iff M.f K
  have hsplit := ncyc_split (frPerm M.f K) K hinv
  have hid : ncyc ((frPerm M.f K).subtypePerm (p := fun x => ¬ K x)
      (fun x => not_congr (hinv x))) = Nat.card {x // ¬ K x} := by
    have : (frPerm M.f K).subtypePerm (p := fun x => ¬ K x) (fun x => not_congr (hinv x)) = 1 := by
      ext x; simp [frPerm_of_not M.f K x.2]
    rw [this, ncyc_one]
  have hcard : S.card = Nat.card {x // ¬ K x} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsh : orbits (M.shrink K).f = ncyc ((frPerm M.f K).subtypePerm hinv) := rfl
  rw [hsh, orbits_eq]
  omega

/-- **Splitting off an invariant part.** If both parts are colorable, so is the map. -/
theorem color_of_split {M : Map D} {P : D → Prop} (h : M.Invariant P)
    (h1 : (M.restrict h).FourColorable) (h2 : (M.restrict h.compl).FourColorable) :
    M.FourColorable := by
  classical
  obtain ⟨κ1, hκ1⟩ := h1
  obtain ⟨κ2, hκ2⟩ := h2
  refine ⟨fun z => if hz : P z then κ1 ⟨z, hz⟩ else κ2 ⟨z, hz⟩, fun z => ⟨?_, ?_⟩⟩
  · by_cases hz : P z
    · have h' : P (M.f z) := (h.f z).2 hz
      simp only [dite_eq_left hz, dite_eq_left h']; exact (hκ1 ⟨z, hz⟩).1
    · have h' : ¬ P (M.f z) := fun h2 => hz ((h.f z).1 h2)
      simp only [dite_eq_right hz, dite_eq_right h']; exact (hκ2 ⟨z, hz⟩).1
  · by_cases hz : P z
    · have h' : P (M.e z) := (h.e z).2 hz
      simp only [dite_eq_left hz, dite_eq_left h']; exact (hκ1 ⟨z, hz⟩).2
    · have h' : ¬ P (M.e z) := fun h2 => hz ((h.e z).1 h2)
      simp only [dite_eq_right hz, dite_eq_right h']; exact (hκ2 ⟨z, hz⟩).2

theorem restrict_planar {M : Map D} {P : D → Prop} [DecidablePred P] (h : M.Invariant P)
    (hP : M.Planar) : (M.restrict h).Planar ∧ (M.restrict h.compl).Planar := by
  rw [planar_iff_defect] at hP ⊢; rw [planar_iff_defect]
  have := M.defect_split h; omega

theorem restrict_bridgeless {M : Map D} {P : D → Prop} (h : M.Invariant P) (hb : M.Bridgeless) :
    (M.restrict h).Bridgeless :=
  fun z hz => hb z.1 ((Perm.sameCycle_subtypePerm (h := h.f)).1 hz)

/-! ### Node structure after `splitNode` -/

omit [DecidableEq D] [Finite D] in
theorem cube_symm (σ : Perm D) (x : D) : σ (σ (σ x)) = x ↔ σ.symm (σ.symm (σ.symm x)) = x := by
  constructor
  · intro h; conv_lhs => rw [← h]
    simp
  · intro h; conv_lhs => rw [← h]
    simp

theorem shrink_nsymm (hp : G.Plain) {K : D → Prop} (hK : G.EClosed K) (w : {z // K z}) :
    ((G.shrink K).n.symm w).1 = frPerm G.f K (G.e w.1) := by
  have h : (G.shrink K).n.symm w = (G.shrink K).f ((G.shrink K).e w) :=
    (Equiv.symm_apply_eq _).2 ((G.shrink K).nfe w).symm
  rw [h, shrink_f, shrink_e G hp hK]

theorem natCard_lt {α β : Type*} [Finite β] (g : α → β) (hg : Injective g) (b : β)
    (hb : ∀ x, g x ≠ b) : Nat.card α < Nat.card β := by
  classical
  have := Fintype.ofFinite β
  have : Finite α := Finite.of_injective g hg
  have := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem g hg (b := b) (by rintro ⟨x, hx⟩; exact hb x hx)

section Smooth

variable (hp : G.Plain) (hb : G.Bridgeless) {u : D} (h2 : G.n (G.n u) = u) (h1 : G.n u ≠ u)
  (hloop : G.e u ≠ G.n u)

/-- Darts kept when the edge `n u - e (n u)` at the degree-2 node of `u` is contracted. -/
def SmK (G : Map D) (u : D) (z : D) : Prop := z ≠ G.n u ∧ z ≠ G.e (G.n u)

include hp in
theorem smK_eclosed : G.EClosed (SmK G u) := by
  intro z; unfold SmK
  constructor
  · rintro ⟨a, b⟩; exact ⟨fun h => b (by rw [h]), fun h => a (by rw [h, (hp _).1])⟩
  · rintro ⟨a, b⟩; exact ⟨fun h => b (by rw [← h, (hp _).1]), fun h => a (G.e.injective h)⟩

include hp hb h2 h1 hloop in
/-- The local picture at a degree-2 node. -/
theorem smooth_facts :
    G.n.symm u = G.n u ∧ G.n.symm (G.n u) = u ∧ G.f (G.e u) = G.n u ∧ G.f (G.e (G.n u)) = u ∧
    SmK G u u ∧ SmK G u (G.e u) ∧ ¬ SmK G u (G.n u) ∧ ¬ SmK G u (G.e (G.n u)) ∧
    G.f (G.n u) = G.n.symm (G.e (G.n u)) ∧ SmK G u (G.n.symm (G.e (G.n u))) := by
  have nsu : G.n.symm u = G.n u := by rw [Equiv.symm_apply_eq, h2]
  have nsv : G.n.symm (G.n u) = u := by simp
  have fv : G.f (G.n u) = G.n.symm (G.e (G.n u)) := by
    rw [← f_e', (hp _).1]
  refine ⟨nsu, nsv, by rw [f_e', nsu], by rw [f_e', nsv], ⟨Ne.symm h1, ?_⟩, ⟨hloop, ?_⟩,
    fun h => h.1 rfl, fun h => h.2 rfl, fv, ⟨?_, ?_⟩⟩
  · intro h; apply hloop
    calc G.e u = G.e (G.e (G.n u)) := by rw [← h]
    _ = G.n u := (hp _).1
  · intro h; exact h1 (G.e.injective h).symm
  · intro h; apply hloop
    have : G.e (G.n u) = u := by rw [(Equiv.symm_apply_eq _).1 h, h2]
    calc G.e u = G.e (G.e (G.n u)) := by rw [this]
    _ = G.n u := (hp _).1
  · intro h; apply hb (G.n u)
    rw [show G.e (G.n u) = G.f (G.n u) by rw [fv, h]]; exact sc_f _

include hp hb h2 h1 hloop in
/-- Colorings of the smoothed map lift. -/
theorem smooth_lift {κ : {z // SmK G u z} → Fin 4} (hκ : (G.shrink (SmK G u)).Coloring κ) :
    G.FourColorable := by
  classical
  obtain ⟨nsu, nsv, feu, fev, Ku, Keu, Kv, Kev, fv, Ka1⟩ := smooth_facts hp hb h2 h1 hloop
  have hK := smK_eclosed (u := u) hp
  have Sf : ∀ (w : {z // (SmK G u) z}), ((G.shrink (SmK G u)).f w).1 = frPerm G.f (SmK G u) w.1 := fun w => rfl
  have Se : ∀ (w : {z // (SmK G u) z}), ((G.shrink (SmK G u)).e w).1 = G.e w.1 := fun w => shrink_e G hp hK w
  let κ' : D → Fin 4 := fun z => if h : (SmK G u) z then κ ⟨z, h⟩ else
    if z = G.n u then κ ⟨G.e u, Keu⟩ else κ ⟨u, Ku⟩
  have kK : ∀ z (h : (SmK G u) z), κ' z = κ ⟨z, h⟩ := fun z h => by simp only [κ', dite_eq_left h]
  have kv : κ' (G.n u) = κ ⟨G.e u, Keu⟩ := by simp only [κ', dite_eq_right Kv]; rfl
  have kev : κ' (G.e (G.n u)) = κ ⟨u, Ku⟩ := by
    have : G.e (G.n u) ≠ G.n u := (hp _).2
    simp only [κ', dite_eq_right Kev, ite_eq_right this]
  have kf : ∀ (w : {z // (SmK G u) z}), κ ((G.shrink (SmK G u)).f w) = κ w := fun w => (hκ w).1
  have ke : ∀ (w : {z // (SmK G u) z}), κ ((G.shrink (SmK G u)).e w) ≠ κ w := fun w => (hκ w).2
  have fr1 : ∀ z, (SmK G u) z → (SmK G u) (G.f z) → frPerm G.f (SmK G u) z = G.f z := fun z hz h => frPerm_eq_of_mem _ _ hz h
  have fr2 : ∀ z, (SmK G u) z → ¬ (SmK G u) (G.f z) → (SmK G u) (G.f (G.f z)) → frPerm G.f (SmK G u) z = G.f (G.f z) :=
    fun z hz h1' h2' => frPerm_eq _ _ hz ⟨2, by omega, rfl, h2', fun i hi hi2 => by
      obtain rfl : i = 1 := by omega
      exact h1'⟩
  refine ⟨κ', fun z => ⟨?_, ?_⟩⟩
  · by_cases hz : (SmK G u) z
    · by_cases hfz : (SmK G u) (G.f z)
      · rw [kK z hz, kK _ hfz, ← kf ⟨z, hz⟩]; congr 1; apply Subtype.ext; rw [Sf, fr1 z hz hfz]
      · have : G.f z = G.n u ∨ G.f z = G.e (G.n u) := by
          by_contra h; push Not at h; exact hfz ⟨h.1, h.2⟩
        rcases this with h | h
        · have hz' : z = G.e u := G.f.injective (h.trans feu.symm)
          rw [h, kv, kK z hz]; congr 1; exact Subtype.ext hz'.symm
        · rw [h, kev, kK z hz, ← kf ⟨z, hz⟩]; congr 1; apply Subtype.ext
          rw [Sf, fr2 z hz hfz (by rw [h, fev]; exact Ku), h, fev]
    · have : z = G.n u ∨ z = G.e (G.n u) := by
        by_contra h; push Not at h; exact hz ⟨h.1, h.2⟩
      rcases this with rfl | rfl
      · rw [kv, fv, kK _ Ka1, ← kf ⟨G.e u, Keu⟩]; congr 1; apply Subtype.ext
        rw [Sf, fr2 _ Keu (by rw [feu]; exact Kv) (by rw [feu, fv]; exact Ka1), feu, fv]
      · rw [fev, kev, kK _ Ku]
  · by_cases hz : (SmK G u) z
    · have hez : (SmK G u) (G.e z) := (hK z).2 hz
      rw [kK z hz, kK _ hez]
      have := ke ⟨z, hz⟩
      rwa [show (G.shrink (SmK G u)).e ⟨z, hz⟩ = ⟨G.e z, hez⟩ from Subtype.ext (Se _)] at this
    · have : z = G.n u ∨ z = G.e (G.n u) := by
        by_contra h; push Not at h; exact hz ⟨h.1, h.2⟩
      have keu := ke ⟨u, Ku⟩
      rw [show (G.shrink (SmK G u)).e ⟨u, Ku⟩ = ⟨G.e u, Keu⟩ from Subtype.ext (Se _)] at keu
      rcases this with rfl | rfl
      · rw [kv, kev]; exact fun h => keu h.symm
      · rw [(hp _).1, kv, kev]; exact keu

include hp hb h2 h1 hloop in
/-- Smoothing keeps darts of degree-3 nodes good. -/
theorem smooth_good (w : {z // SmK G u z}) (hw : ¬ G.Bad w.1) :
    ¬ (G.shrink (SmK G u)).Bad w := by
  classical
  obtain ⟨nsu, nsv, feu, fev, Ku, Keu, Kv, Kev, fv, Ka1⟩ := smooth_facts hp hb h2 h1 hloop
  have hK := smK_eclosed (u := u) hp
  have hν : ∀ w : {z // SmK G u z}, ((G.shrink (SmK G u)).n.symm w).1 =
      frPerm G.f (SmK G u) (G.e w.1) := fun w => shrink_nsymm hp hK w
  have fr1 : ∀ z, SmK G u z → SmK G u (G.f z) → frPerm G.f (SmK G u) z = G.f z :=
    fun z hz h => frPerm_eq_of_mem _ _ hz h
  have fr2 : ∀ z, SmK G u z → ¬ SmK G u (G.f z) → SmK G u (G.f (G.f z)) →
      frPerm G.f (SmK G u) z = G.f (G.f z) :=
    fun z hz h1' h2' => frPerm_eq _ _ hz ⟨2, by omega, rfl, h2', fun i hi hi2 => by
      obtain rfl : i = 1 := by omega
      exact h1'⟩
  set ν : D → D := fun z => frPerm G.f (SmK G u) (G.e z) with hνdef
  have ν1 : ∀ z, SmK G u z → SmK G u (G.n.symm z) → ν z = G.n.symm z := by
    intro z hz h; show frPerm G.f (SmK G u) (G.e z) = _
    rw [fr1 _ ((hK z).2 hz) (by rw [f_e']; exact h), f_e']
  -- the node of `e v`
  set ev := G.e (G.n u)
  set a1 := G.n.symm ev
  set a2 := G.n.symm a1
  have νu : ν u = a1 := by
    show frPerm G.f (SmK G u) (G.e u) = a1
    rw [fr2 _ Keu (by rw [feu]; exact Kv) (by rw [feu, fv]; exact Ka1), feu, fv]
  -- reduce to a statement on `ν`
  intro hS
  apply hS
  rw [cube_symm]
  apply Subtype.ext
  rw [hν, hν, hν]
  show ν (ν (ν w.1)) = w.1
  have hz3 : G.n.symm (G.n.symm (G.n.symm w.1)) = w.1 := (cube_symm _ _).1 (not_not.1 hw)
  obtain ⟨z, Kz⟩ := w
  simp only at hz3 ⊢
  -- the node of `e v` is cubic when `z` is on it
  have cyc_ev : G.n.symm a2 = ev → SmK G u a2 ∧ ν a2 = u ∧ ν a1 = a2 := by
    intro h3
    have Ka2 : SmK G u a2 := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · -- `a2 = v` gives `e v = u`
        apply hloop
        have : ev = u := by rw [← h3, h, nsv]
        calc G.e u = G.e ev := by rw [this]
        _ = G.n u := (hp _).1
      · exact Ka1.2 (by rw [h] at h3; exact h3)
    refine ⟨Ka2, ?_, ν1 _ Ka1 Ka2⟩
    show frPerm G.f (SmK G u) (G.e a2) = u
    rw [fr2 _ ((hK _).2 Ka2) (by rw [f_e', h3]; exact Kev) (by rw [f_e', h3, fev]; exact Ku),
      f_e', h3, fev]
  by_cases k1 : SmK G u (G.n.symm z)
  · by_cases k2 : SmK G u (G.n.symm (G.n.symm z))
    · rw [ν1 z Kz k1, ν1 _ k1 k2, ν1 _ k2 (by rw [hz3]; exact Kz), hz3]
    · -- `n⁻² z = e v`, so `z = a1`
      have hv : G.n.symm (G.n.symm z) ≠ G.n u := by
        intro h
        have : z = u := by rw [← hz3, h, nsv]
        rw [this, nsu, nsv] at h; exact h1 h.symm
      have he : G.n.symm (G.n.symm z) = ev := by
        by_contra h; exact k2 ⟨hv, h⟩
      have hza : z = a1 := by rw [← hz3, he]
      have h3 : G.n.symm a2 = ev := by
        show G.n.symm (G.n.symm (G.n.symm ev)) = ev
        rw [show G.n.symm ev = z from hza.symm]; exact he
      obtain ⟨_, e2, e1⟩ := cyc_ev h3
      rw [hza, e1, e2, νu]
  · -- `n⁻¹ z = e v`, so `z = a2`
    have hv : G.n.symm z ≠ G.n u := by
      intro h
      have hzu : z = u := by rw [(Equiv.symm_apply_eq _).1 h, h2]
      rw [hzu, nsu, nsv, nsu] at hz3; exact h1 hz3
    have he : G.n.symm z = ev := by
      by_contra h; exact k1 ⟨hv, h⟩
    have h3 : G.n.symm a2 = ev := by
      show G.n.symm (G.n.symm (G.n.symm ev)) = ev
      rw [← he, hz3]
    have hza : z = a2 := by
      show z = G.n.symm (G.n.symm ev)
      rw [← he]; rw [hz3]
    obtain ⟨_, e2, e1⟩ := cyc_ev h3
    rw [hza, e2, νu, e1]

include hp hb h2 h1 hloop in
/-- Smoothing lowers the number of bad darts. -/
theorem smooth_bad_lt : (G.shrink (SmK G u)).bad < G.bad := by
  classical
  obtain ⟨nsu, nsv, feu, fev, Ku, Keu, Kv, Kev, fv, Ka1⟩ := smooth_facts hp hb h2 h1 hloop
  have hbv : G.Bad (G.n u) := by
    intro h; rw [h2, h2] at h; exact h1 h.symm
  let g : {w // (G.shrink (SmK G u)).Bad w} → {z // G.Bad z} := fun w =>
    ⟨w.1.1, fun h => smooth_good hp hb h2 h1 hloop w.1 (not_not.2 h) w.2⟩
  have hg : Injective g := by
    intro x y h
    have h' : (g x).1 = (g y).1 := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  exact natCard_lt g hg ⟨G.n u, hbv⟩ (by
    rintro ⟨⟨z, hz⟩, _⟩ h; exact hz.1 (congrArg Subtype.val h))

end Smooth

section SplitN

variable {M : Map D} {a b : D}

theorem split_n_inl (hab : a ≠ b) (x : D) : (splitNode M a b).n (.inl x) =
    if x = a then pD else if x = b then qD else .inl (M.n x) := by
  have : (splitNode M a b).n (.inl x) = (split2 M a b).n (.inl x) := by
    simp only [splitNode, stepNF_n, Perm.mul_apply]
    rw [swap_apply_of_ne_of_ne (by simp) (by simp)]
  rw [this, split2_n hab]

theorem split_n_p (hab : a ≠ b) : (splitNode M a b).n pD = .inl (M.n b) := by
  simp [splitNode, split2, split1, stepNF_n, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne,
    Ne.symm hab]

theorem split_n_q (_hab : a ≠ b) : (splitNode M a b).n qD = .inl (M.n a) := by
  simp [splitNode, split2, split1, stepNF_n, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne]

omit [DecidableEq D] in
/-- On a node of degree ≥ 4 every dart is bad. -/
theorem bad_of_node {M : Map D} {a z : D} (ha : M.Bad a) (h : M.n.SameCycle a z) : M.Bad z := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  intro hz
  apply ha
  have : (M.n ^ m) (M.n (M.n (M.n a))) = (M.n ^ m) a := by
    have c : ∀ x, (M.n ^ m) (M.n x) = M.n ((M.n ^ m) x) := fun x => by
      rw [← Perm.mul_apply, ← Perm.mul_apply, ← pow_succ, ← pow_succ']
    rw [c, c, c, hz]
  exact (M.n ^ m).injective this

/-- **Splitting a node of degree ≥ 4** at `a, n² a` lowers the number of bad darts. -/
theorem split_bad_lt {a : D} (hn1 : M.n a ≠ a) (h2 : M.n (M.n a) ≠ a) (ha : M.Bad a) :
    (splitNode M a (M.n (M.n a))).bad < M.bad := by
  classical
  set b := M.n (M.n a) with hbdef
  have hab : a ≠ b := Ne.symm h2
  have hna_a : M.n a ≠ a := hn1
  have hna_b : M.n a ≠ b := fun h => hn1 (M.n.injective h.symm)
  set N := splitNode M a b
  have nA : N.n (.inl a) = pD := by rw [split_n_inl hab, ite_eq_left rfl]
  have nP : N.n pD = .inl (M.n b) := split_n_p hab
  have nNA : N.n (.inl (M.n a)) = .inl b := by
    rw [split_n_inl hab, ite_eq_right hna_a, ite_eq_right hna_b]
  have nB : N.n (.inl b) = qD := by rw [split_n_inl hab, ite_eq_right (Ne.symm hab), ite_eq_left rfl]
  have nQ : N.n qD = .inl (M.n a) := split_n_q hab
  -- darts away from the node keep their node
  have away : ∀ z, ¬ M.n.SameCycle a z → N.n (.inl z) = .inl (M.n z) := by
    intro z hz
    have h1 : z ≠ a := fun h => hz (h ▸ Perm.SameCycle.refl _ _)
    have h2' : z ≠ b := fun h => hz (by rw [h, hbdef]; exact ⟨2, by simp [pow_two]⟩)
    rw [split_n_inl hab, ite_eq_right h1, ite_eq_right h2']
  have scn : ∀ z, ¬ M.n.SameCycle a z → ¬ M.n.SameCycle a (M.n z) :=
    fun z hz h => hz (h.trans (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)).symm)
  have away3 : ∀ z, ¬ M.n.SameCycle a z →
      N.n (N.n (N.n (.inl z))) = .inl (M.n (M.n (M.n z))) := by
    intro z hz
    rw [away z hz, away _ (scn z hz), away _ (scn _ (scn z hz))]
  -- the injection
  have hBad : ∀ w : {w // N.Bad w}, ∃ z, w.1 = .inl z ∧ M.Bad z ∨ w.1 = pD := by
    rintro ⟨w | r, hw⟩
    · by_cases hz : M.n.SameCycle a w
      · exact ⟨w, Or.inl ⟨rfl, bad_of_node ha hz⟩⟩
      · refine ⟨w, Or.inl ⟨rfl, fun h => hw ?_⟩⟩
        show N.n (N.n (N.n (.inl w))) = .inl w
        rw [away3 w hz, h]
    · cases r
      · exact ⟨a, Or.inr rfl⟩
      · exfalso; apply hw; show N.n (N.n (N.n qD)) = qD; rw [nQ, nNA, nB]
  let g : {w // N.Bad w} → {z // M.Bad z} := fun w =>
    match w with
    | ⟨.inl z, hw⟩ => ⟨z, by
        by_cases hz : M.n.SameCycle a z
        · exact bad_of_node ha hz
        · exact fun h => hw (by show N.n (N.n (N.n (.inl z))) = .inl z; rw [away3 z hz, h])⟩
    | ⟨.inr _, _⟩ => ⟨M.n a, bad_of_node ha ⟨1, by simp⟩⟩
  have notNA : ¬ N.Bad (.inl (M.n a)) := fun h => h (by rw [nNA, nB, nQ])
  have notB : ¬ N.Bad (.inl b) := fun h => h (by rw [nB, nQ, nNA])
  have notQ : ¬ N.Bad qD := fun h => h (by rw [nQ, nNA, nB])
  have hg : Injective g := by
    rintro ⟨w1 | r1, h1⟩ ⟨w2 | r2, h2⟩ hgw
    · simp only [g, Subtype.mk.injEq] at hgw; subst hgw; rfl
    · simp only [g, Subtype.mk.injEq] at hgw; subst hgw; exact absurd h1 notNA
    · simp only [g, Subtype.mk.injEq] at hgw; subst hgw; exact absurd h2 notNA
    · cases r1 <;> cases r2
      · rfl
      · exact absurd h2 notQ
      · exact absurd h1 notQ
      · rfl
  exact natCard_lt g hg ⟨b, bad_of_node ha ⟨2, by simp [hbdef, pow_two]⟩⟩ (by
    rintro ⟨w | r, hw⟩ h
    · simp only [g, Subtype.mk.injEq] at h; subst h; exact notB hw
    · simp only [g, Subtype.mk.injEq] at h; exact hna_b h)

end SplitN

/-- A degree-2 node whose two darts form one edge is a whole component (two faces). -/
theorem loop_colorable (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    {u : D} (h2 : G.n (G.n u) = u) (h1 : G.n u ≠ u) (hl : G.e u = G.n u) : G.FourColorable := by
  classical
  set P : D → Prop := fun z => z = u ∨ z = G.n u
  have ev : G.e (G.n u) = u := by rw [← hl, (hp u).1]
  have fz : ∀ z, G.f z = G.n.symm (G.e z) := fun z => by rw [← f_e', (hp z).1]
  have fu : G.f u = u := by rw [fz, hl]; simp
  have fv : G.f (G.n u) = G.n u := by rw [fz, ev, Equiv.symm_apply_eq, h2]
  have hI : G.Invariant P := by
    have gen : ∀ (σ : Perm D), (σ u = u ∧ σ (G.n u) = G.n u) ∨ (σ u = G.n u ∧ σ (G.n u) = u) →
        ∀ z, P (σ z) ↔ P z := by
      intro σ hσ z
      have hu : P (σ u) := by rcases hσ with ⟨a, _⟩ | ⟨a, _⟩ <;> simp [P, a]
      have hv : P (σ (G.n u)) := by rcases hσ with ⟨_, b⟩ | ⟨_, b⟩ <;> simp [P, b]
      constructor
      · intro h
        by_contra hz
        have hz1 : z ≠ u := fun e => hz (Or.inl e)
        have hz2 : z ≠ G.n u := fun e => hz (Or.inr e)
        rcases hσ with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases h with h | h
        · exact hz1 (σ.injective (h.trans a.symm))
        · exact hz2 (σ.injective (h.trans b.symm))
        · exact hz2 (σ.injective (h.trans b.symm))
        · exact hz1 (σ.injective (h.trans a.symm))
      · rintro (rfl | rfl)
        · exact hu
        · exact hv
    exact ⟨gen G.e (Or.inr ⟨hl, ev⟩), gen G.n (Or.inr ⟨rfl, h2⟩), gen G.f (Or.inl ⟨fu, fv⟩)⟩
  apply color_of_split hI
  · refine ⟨fun w => if w.1 = u then 0 else 1, fun w => ⟨?_, ?_⟩⟩
    · have : (G.restrict hI).f w = w := by
        apply Subtype.ext; show G.f w.1 = w.1
        rcases w.2 with h | h <;> rw [h]
        · exact fu
        · exact fv
      rw [this]
    · show (if G.e w.1 = u then (0 : Fin 4) else 1) ≠ if w.1 = u then 0 else 1
      rcases w.2 with h | h <;> rw [h]
      · rw [hl, ite_eq_right h1, ite_eq_left rfl]; decide
      · rw [ev, ite_eq_left rfl, ite_eq_right h1]; decide
  · obtain ⟨hP1, hP2⟩ := restrict_planar hI hP
    have hf := (G.orbits_split hI).2.2
    have h2f := two_faces (restrict_bridgeless hI hb) ⟨u, Or.inl rfl⟩
    exact hmin _ _ hP2 (plain_restrict hp hI.compl) (restrict_bridgeless hI.compl hb) (by omega)

/-- **Reduction to cubic maps.** If no planar plain bridgeless cubic map without pinches is a
face-minimal counterexample, every planar plain bridgeless map is colorable. -/
theorem colorable_of_noGood
    (hno : ∀ (D : Type u) [DecidableEq D] [Finite D] (G : Map D), G.Planar → G.Plain →
      G.Bridgeless → G.Cubic → G.NoPinch → G.MinBelow → ¬ G.FourColorable → False) :
    ∀ (F : ℕ) (D : Type u) [DecidableEq D] [Finite D] (G : Map D), orbits G.f < F →
      G.Planar → G.Plain → G.Bridgeless → G.FourColorable := by
  intro F
  induction F with
  | zero => intro D _ _ G h; omega
  | succ F ihF =>
    intro D _ _ G hF hP hp hb
    have hminF : ∀ (D' : Type u) [DecidableEq D'] [Finite D'] (M : Map D'), orbits M.f ≤ F →
        M.MinBelow := fun D' _ _ M hM D'' _ _ M' hP' hp' hb' hlt => ihF D'' M' (by omega) hP' hp' hb'
    suffices H : ∀ (B : ℕ) (D' : Type u) [DecidableEq D'] [Finite D'] (M : Map D'), M.bad < B →
        orbits M.f ≤ F → M.Planar → M.Plain → M.Bridgeless → M.FourColorable from
      H _ D G (Nat.lt_succ_self _) (by omega) hP hp hb
    intro B
    induction B with
    | zero => intro D' _ _ M h; omega
    | succ B ihB =>
      intro D' _ _ M hB hMF hMP hMp hMb
      classical
      by_contra hnc
      have hmin := hminF D' M hMF
      have deg1 : ∀ z, M.n z ≠ z := by
        intro z h
        apply hMb z
        have : M.f (M.e z) = z := by rw [f_e', Equiv.symm_apply_eq, h]
        exact (this ▸ sc_f (M.e z)).symm
      by_cases hall : ∀ z, ¬ M.Bad z
      · have hc : M.Cubic := fun z => not_not.1 (hall z)
        have hn : M.NoPinch := fun z h =>
          hnc (pinch hMp hMP hMb hmin (Ne.symm (deg1 z)) ⟨1, by simp⟩ h)
        exact hno D' M hMP hMp hMb hc hn hmin hnc
      push Not at hall
      obtain ⟨z, hz⟩ := hall
      by_cases h2 : M.n (M.n z) = z
      · by_cases hl : M.e z = M.n z
        · exact hnc (loop_colorable hMp hMP hMb hmin h2 (deg1 z) hl)
        · have hK := smK_eclosed (G := M) (u := z) hMp
          have hlt := smooth_bad_lt hMp hMb h2 (deg1 z) hl
          have := ihB _ (M.shrink (SmK M z)) (by omega)
            ((M.faces_shrink_le _).trans hMF) (M.planar_shrink hMp hK hMP)
            (M.plain_shrink hMp hK) (M.bridgeless_shrink hMp hK hMb)
          obtain ⟨κ, hκ⟩ := this
          exact hnc (smooth_lift hMp hMb h2 (deg1 z) hl hκ)
      · by_cases hf : M.f.SameCycle z (M.n (M.n z))
        · exact hnc (pinch hMp hMP hMb hmin (Ne.symm h2) ⟨2, by simp [pow_two]⟩ hf)
        · have hlt := split_bad_lt (M := M) (deg1 z) h2 hz
          have hab : z ≠ M.n (M.n z) := Ne.symm h2
          have hn2 : M.n.SameCycle z (M.n (M.n z)) := ⟨2, by simp [pow_two]⟩
          have := ihB _ (splitNode M z (M.n (M.n z))) (by omega)
            (by rw [split_faces hab]; exact hMF) (split_planar hab hn2 hf hMP)
            (split_plain hMp) (split_bridgeless hab hMb hf)
          obtain ⟨κ, hκ⟩ := this
          exact hnc ⟨_, (split_coloring hab hκ).1⟩

end Map

end FCT

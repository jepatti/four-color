module

public import FCT.StepNF
public import FCT.Iso
public import FCT.Restrict
public import FCT.Perm.Merge

@[expose] public section

/-!
# Adding one edge to a map

`M.splitNode a b` (on darts `D ⊕ Bool`): a new edge `p = inr false`, `q = inr true` is put into
the node of `a` and `b` (same node, different faces), splitting that node in two. Faces are
unchanged except that `q` joins the face of `a` and `p` the face of `b`. Planar if `M` is,
bridgeless if `M` is, colorings restrict to colorings of `M` with `a`, `b` colored apart.
-/

namespace FCT

open Equiv Function Relation

universe u

set_option linter.unusedSectionVars false

section Detour

variable {D : Type u} [Finite D] [DecidableEq D] (σ : Perm D) (τ : Perm (D ⊕ Bool))

/-- `τ` follows `σ` on `D`, possibly through extra darts of `Bool`. -/
structure Detour : Prop where
  step : ∀ x, ∃ j, 0 < j ∧ (⇑τ)^[j] (.inl x) = .inl (σ x) ∧
    ∀ i, 0 < i → i < j → ((⇑τ)^[i] (.inl x)).isLeft = false
  back : ∀ r, ∃ j, ((⇑τ)^[j] (.inr r)).isLeft = true

variable {σ τ}

/-- Only the `step` half: `σ`-cycles lie inside `τ`-cycles. -/
theorem sameCycle_of_step (hs : ∀ x, ∃ j, (⇑τ)^[j] (.inl x) = .inl (σ x)) {x y : D}
    (h : σ.SameCycle x y) : τ.SameCycle (.inl x) (.inl y) :=
  sameCycle_rec σ (R := fun x y => τ.SameCycle (.inl x) (.inl y))
    ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
    (by intro z; obtain ⟨j, hj⟩ := hs z; rw [← hj]; exact sameCycle_iter τ j _) h

theorem Detour.hit (h : Detour σ τ) (u : D ⊕ Bool) : ∃ j, ((⇑τ)^[j] u).isLeft = true := by
  rcases u with x | r
  · exact ⟨0, rfl⟩
  · exact h.back r

open Classical in
/-- The first dart of `D` on the forward `τ`-walk from `u`. -/
noncomputable def Detour.proj (h : Detour σ τ) (u : D ⊕ Bool) : D :=
  ((⇑τ)^[Nat.find (h.hit u)] u).getLeft (Nat.find_spec (h.hit u))

theorem Detour.proj_spec (h : Detour σ τ) (u : D ⊕ Bool) :
    (⇑τ)^[Nat.find (h.hit u)] u = .inl (h.proj u) := by
  classical
  unfold Detour.proj
  exact (Sum.inl_getLeft _ _).symm

theorem Detour.proj_inl (h : Detour σ τ) (x : D) : h.proj (.inl x) = x := by
  classical
  have h0 : Nat.find (h.hit (.inl x)) = 0 := (Nat.find_eq_zero _).2 rfl
  have := h.proj_spec (.inl x)
  rw [h0] at this
  simpa using this.symm

/-- If `u` is an extra dart, its first `D` dart is that of `τ u`. -/
theorem Detour.proj_right (h : Detour σ τ) {u : D ⊕ Bool} (hu : u.isLeft = false) :
    h.proj (τ u) = h.proj u := by
  classical
  have hpos : Nat.find (h.hit u) ≠ 0 := by
    intro h0; have := Nat.find_spec (h.hit u); rw [h0, Function.iterate_zero_apply] at this
    rw [this] at hu; exact Bool.noConfusion hu
  obtain ⟨m, hm⟩ : ∃ m, Nat.find (h.hit u) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hpos).symm⟩
  have hfind : Nat.find (h.hit (τ u)) = m := by
    rw [Nat.find_eq_iff]
    constructor
    · have := Nat.find_spec (h.hit u); rw [hm, iterate_succ_apply] at this; exact this
    · intro n hn hl
      have := Nat.find_min (h.hit u) (show n + 1 < Nat.find (h.hit u) by omega)
      rw [iterate_succ_apply] at this; exact this hl
  have e1 := h.proj_spec (τ u)
  have e2 := h.proj_spec u
  rw [hfind] at e1; rw [hm, iterate_succ_apply, e1] at e2
  exact Sum.inl_injective e2

theorem Detour.proj_step (h : Detour σ τ) (x : D) : h.proj (τ (.inl x)) = σ x := by
  classical
  obtain ⟨j, hj, hjx, hI⟩ := h.step x
  -- walk the extra darts after `inl x`
  have walk : ∀ k i, j - i = k → 1 ≤ i → i ≤ j → h.proj ((⇑τ)^[i] (.inl x)) = σ x := by
    intro k
    induction k with
    | zero =>
      intro i hk h1 h2
      have : i = j := by omega
      subst this; rw [hjx, h.proj_inl]
    | succ k ih =>
      intro i hk h1 h2
      have hi : i < j := by omega
      have hr := hI i (by omega) hi
      rw [← h.proj_right hr, ← iterate_succ_apply' (f := τ)]
      exact ih (i + 1) (by omega) (by omega) (by omega)
  have := walk (j - 1) 1 rfl le_rfl hj
  simpa using this

theorem Detour.reach (h : Detour σ τ) (u : D ⊕ Bool) : τ.SameCycle u (.inl (h.proj u)) := by
  rw [← h.proj_spec u]; exact sameCycle_iter τ _ u

theorem Detour.sameCycle_iff (h : Detour σ τ) (x y : D) :
    τ.SameCycle (.inl x) (.inl y) ↔ σ.SameCycle x y := by
  constructor
  · intro hs
    have := sameCycle_rec τ (R := fun u w => σ.SameCycle (h.proj u) (h.proj w))
      ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (by
        intro u
        rcases hu : u.isLeft with _ | _
        · rw [h.proj_right hu]
        · rcases u with z | r
          · rw [h.proj_step, h.proj_inl]; exact ⟨1, by simp⟩
          · simp at hu) hs
    simpa [h.proj_inl] using this
  · intro hs
    exact sameCycle_rec σ (R := fun x y => τ.SameCycle (.inl x) (.inl y))
      ⟨fun _ => Perm.SameCycle.refl _ _, fun h => h.symm, fun h1 h2 => h1.trans h2⟩
      (by intro z; obtain ⟨j, -, hj, -⟩ := h.step z; rw [← hj]; exact sameCycle_iter τ j _) hs

theorem Detour.ncyc_eq (h : Detour σ τ) : ncyc τ = ncyc σ := by
  unfold ncyc
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.map (fun x => (Sum.inl x : D ⊕ Bool)) (fun x y hxy => (h.sameCycle_iff x y).2 hxy))
    ⟨?_, ?_⟩)
  · intro c d hcd
    induction c using Quotient.inductionOn
    induction d using Quotient.inductionOn
    exact Quotient.sound ((h.sameCycle_iff _ _).1 (Quotient.exact hcd))
  · intro c
    induction c using Quotient.inductionOn with
    | h u => exact ⟨⟦h.proj u⟧, Quotient.sound (h.reach u).symm⟩

end Detour

namespace Map

variable {D : Type u} [Finite D] [DecidableEq D]

/-- The one-edge map on two darts. -/
def edgeMap : Map Bool := ⟨swap false true, 1, swap false true, by decide⟩

theorem ncyc_swap_bool : ncyc (swap false true) = 1 := by
  have h1 : ncyc (swap false true) < 2 := by
    have := ncyc_lt_card_of_ne (p := swap false true) (x := false) (by decide)
    simpa using this
  have h2 : 0 < ncyc (swap false true) := by
    unfold ncyc; exact Nat.card_pos
  omega

theorem defect_edgeMap : edgeMap.defect = 0 := by
  have hc : edgeMap.components = 1 := by
    rw [components_eq]; unfold ncomp
    have : Subsingleton (Quotient (linkSetoid edgeMap.e edgeMap.n edgeMap.f)) := by
      constructor
      intro c d
      induction c using Quotient.inductionOn
      induction d using Quotient.inductionOn
      rename_i x y
      apply Quotient.sound
      have key : ∀ z : Bool, EqvGen (linkRel edgeMap.e edgeMap.n edgeMap.f) false z := by
        intro z; cases z
        · exact EqvGen.refl _
        · exact EqvGen.rel _ _ (Or.inl rfl)
      exact EqvGen.trans _ _ _ (EqvGen.symm _ _ (key x)) (key y)
    have h1 := Nat.card_pos (α := Quotient (linkSetoid edgeMap.e edgeMap.n edgeMap.f))
    have h2 := Finite.card_le_one_iff_subsingleton.2 this
    omega
  unfold defect
  rw [hc, orbits_eq, orbits_eq, orbits_eq]
  show Nat.card Bool + 2 * 1 - (ncyc (swap false true) + ncyc 1 + ncyc (swap false true)) = 0
  rw [ncyc_swap_bool, ncyc_one]; simp

/-- `M` together with a separate new edge `p = inr false`, `q = inr true`. -/
def edgeBase (M : Map D) : Map (D ⊕ Bool) :=
  ⟨Equiv.sumCongr M.e (swap false true), Equiv.sumCongr M.n 1, Equiv.sumCongr M.f (swap false true),
    by rintro (x | x) <;> simp [M.nfe]⟩

theorem edgeBase_inv (M : Map D) : (edgeBase M).Invariant (fun u => u.isLeft = true) :=
  ⟨by rintro (x | x) <;> rfl, by rintro (x | x) <;> rfl, by rintro (x | x) <;> rfl⟩

theorem defect_edgeBase (M : Map D) : (edgeBase M).defect = M.defect := by
  rw [defect_split (edgeBase_inv M)]
  have hL : ((edgeBase M).restrict (edgeBase_inv M)).defect = M.defect := by
    symm
    let φ : D ≃ {u : D ⊕ Bool // u.isLeft = true} :=
      ⟨fun x => ⟨.inl x, rfl⟩, fun u => u.1.getLeft u.2, fun x => rfl,
        fun u => Subtype.ext (Sum.inl_getLeft _ _)⟩
    exact defect_congr φ M _ (fun x => rfl) (fun x => rfl) (fun x => rfl)
  have hR : ((edgeBase M).restrict (edgeBase_inv M).compl).defect = 0 := by
    rw [← defect_edgeMap]
    symm
    let φ : Bool ≃ {u : D ⊕ Bool // ¬ u.isLeft = true} :=
      ⟨fun b => ⟨.inr b, by simp⟩, fun u => u.1.getRight (by simpa using u.2), fun b => rfl,
        fun u => Subtype.ext (Sum.inr_getRight _ _)⟩
    refine defect_congr φ edgeMap _ ?_ ?_ ?_ <;> intro b <;> cases b <;> rfl
  omega

/-! ### Splitting a node by a new edge -/

section Split

variable (M : Map D) (a b : D)

abbrev pD : D ⊕ Bool := .inr false
abbrev qD : D ⊕ Bool := .inr true

def split1 : Map (D ⊕ Bool) := (edgeBase M).stepNF (.inl a) pD
def split2 : Map (D ⊕ Bool) := (split1 M a).stepNF (.inl b) qD
/-- Split the node of `a` and `b` by a new edge `p q`. -/
def splitNode : Map (D ⊕ Bool) := (split2 M a b).stepNF pD qD

variable {M a b}

theorem isLeft_rec {τ : Perm (D ⊕ Bool)} (hτ : ∀ u, (τ u).isLeft = u.isLeft) {u w : D ⊕ Bool}
    (h : τ.SameCycle u w) : u.isLeft = w.isLeft :=
  sameCycle_rec τ (R := fun u w => u.isLeft = w.isLeft) ⟨fun _ => rfl, fun h => h.symm,
    fun h1 h2 => h1.trans h2⟩ (fun z => (hτ z).symm) h

theorem split_e (u : D ⊕ Bool) : (splitNode M a b).e u = (edgeBase M).e u := rfl

theorem split_f_inl (hab : a ≠ b) (x : D) : (splitNode M a b).f (.inl x) =
    if M.f x = a then qD else if M.f x = b then pD else .inl (M.f x) := by
  simp only [splitNode, split2, split1, stepNF_f, Perm.mul_apply, edgeBase, Equiv.sumCongr_apply,
    Sum.map_inl]
  by_cases ha : M.f x = a
  · rw [ite_eq_left ha, ha]; simp [swap_apply_of_ne_of_ne]
  · by_cases hb : M.f x = b
    · rw [ite_eq_right ha, ite_eq_left hb, hb]; simp [swap_apply_of_ne_of_ne, Ne.symm hab]
    · rw [ite_eq_right ha, ite_eq_right hb]; simp [swap_apply_of_ne_of_ne, ha, hb]

theorem split_f_p (_hab : a ≠ b) : (splitNode M a b).f pD = .inl b := by
  simp [splitNode, split2, split1, stepNF_f, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne]

theorem split_f_q (hab : a ≠ b) : (splitNode M a b).f qD = .inl a := by
  simp [splitNode, split2, split1, stepNF_f, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne,
    hab]

theorem split_detour (hab : a ≠ b) : Detour M.f (splitNode M a b).f := by
  constructor
  · intro x
    by_cases ha : M.f x = a
    · refine ⟨2, by omega, ?_, ?_⟩
      · simp only [iterate_succ_apply', iterate_zero_apply, split_f_inl hab, ite_eq_left ha]
        rw [split_f_q hab, ha]
      · intro i h1 h2; obtain rfl : i = 1 := by omega
        simp [split_f_inl hab, ha]
    · by_cases hb : M.f x = b
      · refine ⟨2, by omega, ?_, ?_⟩
        · simp only [iterate_succ_apply', iterate_zero_apply, split_f_inl hab, ite_eq_right ha, ite_eq_left hb]
          rw [split_f_p hab, hb]
        · intro i h1 h2; obtain rfl : i = 1 := by omega
          simp [split_f_inl hab, hb, Ne.symm hab]
      · refine ⟨1, by omega, ?_, fun i h1 h2 => by omega⟩
        simp [split_f_inl hab, ha, hb]
  · intro r; refine ⟨1, ?_⟩
    cases r
    · simp [split_f_p hab]
    · simp [split_f_q hab]

theorem split_plain (hp : M.Plain) : (splitNode M a b).Plain := by
  rintro (x | r)
  · refine ⟨?_, ?_⟩
    · simp [split_e, edgeBase, (hp x).1]
    · simp [split_e, edgeBase, (hp x).2]
  · cases r <;> simp [split_e, edgeBase]

theorem split_faces (hab : a ≠ b) : orbits (splitNode M a b).f = orbits M.f :=
  (split_detour hab).ncyc_eq

theorem split_bridgeless (hab : a ≠ b) (hb : M.Bridgeless) (hf : ¬ M.f.SameCycle a b) :
    (splitNode M a b).Bridgeless := by
  have hd := split_detour (M := M) hab
  rintro (x | r) h
  · rw [split_e] at h
    exact hb x ((hd.sameCycle_iff x (M.e x)).1 (by simpa [edgeBase] using h))
  · have hp : (splitNode M a b).f.SameCycle pD (.inl b) := ⟨1, by simp [split_f_p hab]⟩
    have hq : (splitNode M a b).f.SameCycle qD (.inl a) := ⟨1, by simp [split_f_q hab]⟩
    cases r
    · have h' : (splitNode M a b).f.SameCycle pD qD := by simpa [split_e, edgeBase] using h
      exact hf ((hd.sameCycle_iff a b).1 (hq.symm.trans (h'.symm.trans hp)))
    · have h' : (splitNode M a b).f.SameCycle qD pD := by simpa [split_e, edgeBase] using h
      exact hf ((hd.sameCycle_iff a b).1 (hq.symm.trans (h'.trans hp)))

theorem coloring_const {N : Map (D ⊕ Bool)} {κ : D ⊕ Bool → Fin 4} (hκ : N.Coloring κ)
    {u w : D ⊕ Bool} (h : N.f.SameCycle u w) : κ u = κ w :=
  sameCycle_rec N.f (R := fun u w => κ u = κ w) ⟨fun _ => rfl, fun h => h.symm,
    fun h1 h2 => h1.trans h2⟩ (fun z => ((hκ z).1).symm) h

theorem split_coloring (hab : a ≠ b) {κ : D ⊕ Bool → Fin 4} (hκ : (splitNode M a b).Coloring κ) :
    M.Coloring (fun x => κ (.inl x)) ∧ κ (.inl a) ≠ κ (.inl b) := by
  have hd := split_detour (M := M) hab
  refine ⟨fun x => ⟨?_, ?_⟩, ?_⟩
  · exact (coloring_const hκ ((hd.sameCycle_iff x (M.f x)).2 ⟨1, by simp⟩)).symm
  · have := (hκ (.inl x)).2; simpa [split_e, edgeBase] using this
  · have e1 : κ pD = κ (.inl b) := by rw [← split_f_p (M := M) hab]; exact ((hκ pD).1).symm
    have e2 : κ qD = κ (.inl a) := by rw [← split_f_q (M := M) hab]; exact ((hκ qD).1).symm
    have := (hκ pD).2
    rw [split_e] at this
    simp only [edgeBase, Equiv.sumCongr_apply, Sum.map_inr, swap_apply_left] at this
    rw [← e1, ← e2]; exact fun h => this h

theorem split1_n_q : (split1 M a).n qD = qD := by
  simp [split1, stepNF_n, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne]

theorem split1_f (x : D) : (split1 M a).f (.inl x) = if M.f x = a then pD else .inl (M.f x) := by
  by_cases ha : M.f x = a
  · rw [ite_eq_left ha]; simp [split1, stepNF_f, Perm.mul_apply, edgeBase, ha]
  · rw [ite_eq_right ha]; simp [split1, stepNF_f, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne, ha]

theorem split1_f_p : (split1 M a).f pD = qD := by
  simp [split1, stepNF_f, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne]

theorem split1_f_q : (split1 M a).f qD = .inl a := by
  simp [split1, stepNF_f, Perm.mul_apply, edgeBase]

theorem split1_n (x : D) : (split1 M a).n (.inl x) = if x = a then pD else .inl (M.n x) := by
  by_cases ha : x = a
  · rw [ite_eq_left ha, ha]; simp [split1, stepNF_n, Perm.mul_apply, edgeBase]
  · rw [ite_eq_right ha]; simp [split1, stepNF_n, Perm.mul_apply, edgeBase, swap_apply_of_ne_of_ne, ha]

theorem split1_n_p : (split1 M a).n pD = .inl (M.n a) := by
  simp [split1, stepNF_n, Perm.mul_apply, edgeBase]

theorem split2_n (hab : a ≠ b) (x : D) : (split2 M a b).n (.inl x) =
    if x = a then pD else if x = b then qD else .inl (M.n x) := by
  by_cases ha : x = a
  · rw [ite_eq_left ha, ha]
    simp [split2, stepNF_n, Perm.mul_apply, swap_apply_of_ne_of_ne, hab, split1_n]
  · by_cases hb : x = b
    · rw [ite_eq_right ha, ite_eq_left hb, hb]
      simp [split2, stepNF_n, Perm.mul_apply, split1_n_q]
    · rw [ite_eq_right ha, ite_eq_right hb]
      simp [split2, stepNF_n, Perm.mul_apply, swap_apply_of_ne_of_ne, hb, split1_n, ha]

theorem split2_f (hab : a ≠ b) (x : D) : (split2 M a b).f (.inl x) =
    if M.f x = a then pD else if M.f x = b then qD else .inl (M.f x) := by
  by_cases ha : M.f x = a
  · rw [ite_eq_left ha]
    simp [split2, stepNF_f, Perm.mul_apply, split1_f, ha, swap_apply_of_ne_of_ne]
  · by_cases hb : M.f x = b
    · rw [ite_eq_right ha, ite_eq_left hb]
      simp [split2, stepNF_f, Perm.mul_apply, split1_f, hb, Ne.symm hab]
    · rw [ite_eq_right ha, ite_eq_right hb]
      simp [split2, stepNF_f, Perm.mul_apply, split1_f, ha, hb, swap_apply_of_ne_of_ne]

theorem split2_f_p (_hab : a ≠ b) : (split2 M a b).f pD = .inl b := by
  simp [split2, stepNF_f, Perm.mul_apply, split1_f_p]

theorem split2_f_q (hab : a ≠ b) : (split2 M a b).f qD = .inl a := by
  simp [split2, stepNF_f, Perm.mul_apply, split1_f_q, swap_apply_of_ne_of_ne, hab]

theorem conn_isLeft {N : Map (D ⊕ Bool)} (he : ∀ u, (N.e u).isLeft = u.isLeft)
    (hn : ∀ u, (N.n u).isLeft = u.isLeft) (hf : ∀ u, (N.f u).isLeft = u.isLeft) {u w : D ⊕ Bool}
    (h : N.Conn u w) : u.isLeft = w.isLeft := by
  refine eqvGen_le (S := fun u w : D ⊕ Bool => u.isLeft = w.isLeft)
    ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩ ?_ h
  rintro x y (rfl | rfl | rfl)
  · exact (he x).symm
  · exact (hn x).symm
  · exact (hf x).symm

/-- **Splitting a node keeps the defect.** -/
theorem split_defect (hab : a ≠ b) (hn : M.n.SameCycle a b) (hf : ¬ M.f.SameCycle a b) :
    (splitNode M a b).defect = M.defect := by
  have d0 := defect_edgeBase M
  have hBe : ∀ u, ((edgeBase M).e u).isLeft = u.isLeft := by rintro (_ | _) <;> rfl
  have hBn : ∀ u, ((edgeBase M).n u).isLeft = u.isLeft := by rintro (_ | _) <;> rfl
  have hBf : ∀ u, ((edgeBase M).f u).isLeft = u.isLeft := by rintro (_ | _) <;> rfl
  have c1n : ¬ (edgeBase M).n.SameCycle (.inl a) pD := fun h => by
    have := isLeft_rec hBn h; simp at this
  have c1f : ¬ (edgeBase M).f.SameCycle (.inl a) pD := fun h => by
    have := isLeft_rec hBf h; simp at this
  have c1c : ¬ (edgeBase M).Conn (.inl a) pD := fun h => by
    have := conn_isLeft hBe hBn hBf h; simp at this
  have d1 := defect_stepNF_mm_join (edgeBase M) (.inl a) pD c1n c1f c1c
  -- second step
  have c2n : ¬ (split1 M a).n.SameCycle (.inl b) qD := fun h => by
    have := h.eq_of_right (show (split1 M a).n qD = qD from split1_n_q); simp at this
  have hd1 : Detour M.f (split1 M a).f := by
    constructor
    · intro x
      by_cases ha : M.f x = a
      · refine ⟨3, by omega, ?_, ?_⟩
        · simp [split1_f, ha, split1_f_p, split1_f_q]
        · intro i h1 h2
          rcases (show i = 1 ∨ i = 2 by omega) with rfl | rfl
          · simp [split1_f, ha]
          · simp [split1_f, ha, split1_f_p]
      · exact ⟨1, by omega, by simp [split1_f, ha], fun i h1 h2 => by omega⟩
    · intro r; cases r
      · exact ⟨2, by simp [split1_f_p, split1_f_q]⟩
      · exact ⟨1, by simp [split1_f_q]⟩
  have hq1 : (split1 M a).f.SameCycle qD (.inl a) := ⟨1, by simp [split1_f_q]⟩
  have c2f : ¬ (split1 M a).f.SameCycle (.inl b) qD := fun h =>
    hf ((hd1.sameCycle_iff b a).1 (h.trans hq1)).symm
  have hab1 : (split1 M a).n.SameCycle (.inl a) (.inl b) := by
    refine sameCycle_of_step (fun x => ?_) hn
    by_cases ha : x = a
    · exact ⟨2, by simp [split1_n, ha, split1_n_p]⟩
    · exact ⟨1, by simp [split1_n, ha]⟩
  have c2c : (split1 M a).Conn (.inl b) qD :=
    EqvGen.trans _ _ _ (EqvGen.symm _ _ ((split1 M a).conn_of_sameCycle_n hab1))
      (EqvGen.symm _ _ ((split1 M a).conn_of_sameCycle_f hq1))
  have d2 := defect_stepNF_mm_conn (split1 M a) (.inl b) qD c2n c2f c2c
  -- third step
  have hab2 : (split2 M a b).n.SameCycle (.inl a) (.inl b) := by
    refine sameCycle_of_step (fun x => ?_) hn
    by_cases ha : x = a
    · refine ⟨2, ?_⟩
      have : (split2 M a b).n pD = .inl (M.n a) := by
        simp [split2, stepNF_n, Perm.mul_apply, swap_apply_of_ne_of_ne, split1_n_p]
      simp [split2_n hab, ha, this]
    · by_cases hb : x = b
      · refine ⟨2, ?_⟩
        have : (split2 M a b).n qD = .inl (M.n b) := by
          simp [split2, stepNF_n, Perm.mul_apply, split1_n, Ne.symm hab]
        simp [split2_n hab, hb, Ne.symm hab, this]
      · exact ⟨1, by simp [split2_n hab, ha, hb]⟩
  have c3n : (split2 M a b).n.SameCycle pD qD := by
    have h1 : (split2 M a b).n.SameCycle (.inl a) pD := ⟨1, by simp [split2_n hab]⟩
    have h2 : (split2 M a b).n.SameCycle (.inl b) qD := ⟨1, by simp [split2_n hab, Ne.symm hab]⟩
    exact h1.symm.trans (hab2.trans h2)
  have c3f : (split2 M a b).f.SameCycle pD qD := by
    have hm : (swap a b * M.f).SameCycle a b :=
      (sameCycle_swapL_iff_join M.f a b hf a b).2 (Or.inr (Or.inl ⟨Perm.SameCycle.refl _ _,
        Perm.SameCycle.refl _ _⟩))
    have hab3 : (split2 M a b).f.SameCycle (.inl a) (.inl b) := by
      refine sameCycle_of_step (σ := swap a b * M.f) (fun x => ?_) hm
      by_cases ha : M.f x = a
      · exact ⟨2, by simp [split2_f hab, ha, split2_f_p hab, Perm.mul_apply]⟩
      · by_cases hb : M.f x = b
        · exact ⟨2, by simp [split2_f hab, hb, split2_f_q hab, Perm.mul_apply, Ne.symm hab]⟩
        · exact ⟨1, by simp [split2_f hab, ha, hb, Perm.mul_apply, swap_apply_of_ne_of_ne]⟩
    have h1 : (split2 M a b).f.SameCycle pD (.inl b) := ⟨1, by simp [split2_f_p hab]⟩
    have h2 : (split2 M a b).f.SameCycle qD (.inl a) := ⟨1, by simp [split2_f_q hab]⟩
    exact h1.trans (hab3.symm.trans h2.symm)
  have c3c : (splitNode M a b).Conn pD qD := EqvGen.rel _ _ (Or.inl (by simp [split_e, edgeBase]))
  have d3 := defect_stepNF_ss (split2 M a b) pD qD (by simp) c3n c3f c3c
  have e1 : (split1 M a).defect = (edgeBase M).defect := d1
  have e2 : (split2 M a b).defect = (split1 M a).defect + 2 := d2
  have e3 : (splitNode M a b).defect + 2 = (split2 M a b).defect := d3
  omega

theorem split_planar (hab : a ≠ b) (hn : M.n.SameCycle a b) (hf : ¬ M.f.SameCycle a b)
    (hP : M.Planar) : (splitNode M a b).Planar := by
  rw [planar_iff_defect] at hP ⊢; rw [split_defect hab hn hf, hP]

end Split

end Map

end FCT

import FourColor.Geometry

/-!
# Pilot: flipping one edge of a cubic hypermap (Whitehead move)

`flip G d` replaces the E-link `{d, edge d}` between the nodes `N1 = (d, a1, a2)` and
`N2 = (ed, b1, b2)` by the other diagonal.  Edge unchanged; node changes on the six darts;
face changes only by moving `d` into the face of `a1` and `ed` into the face of `b1`.
-/

namespace FourColor.Hypermap

open Equiv Equiv.Perm

variable {D : Type*} [DecidableEq D] (G : Hypermap D) (d : D)

def fa1 : D := G.node d
def fa2 : D := G.node (G.node d)
def fed : D := G.edge d
def fb1 : D := G.node (G.edge d)
def fb2 : D := G.node (G.node (G.edge d))

/-- `d → a1 → b2 → d`, `a2 → ed → b1 → a2`. -/
def flipSigma : Perm D :=
  (swap d (G.fb2 d) * swap d (G.fa1 d)) * (swap (G.fa2 d) (G.fb1 d) * swap (G.fa2 d) (G.fed d))

theorem node_d : G.node d = G.fa1 d := rfl
theorem node_a1 : G.node (G.fa1 d) = G.fa2 d := rfl
theorem node_ed : G.node (G.fed d) = G.fb1 d := rfl
theorem node_b1 : G.node (G.fb1 d) = G.fb2 d := rfl
theorem edge_d : G.edge d = G.fed d := rfl

/-- The 4-cycle `a1 → a2 → b1 → b2 → a1` conjugating `node` to the flipped node. -/
def flipTau (G : Hypermap D) (d : D) : Perm D :=
  swap (G.fa1 d) (G.fb2 d) * swap (G.fa1 d) (G.fb1 d) * swap (G.fa1 d) (G.fa2 d)

def flip : Hypermap D where
  edge := G.edge
  node := G.node * G.flipSigma d
  face := (G.flipSigma d)⁻¹ * G.face
  node_face_edge := by
    rw [mul_assoc G.node, ← mul_assoc (G.flipSigma d), mul_inv_cancel, one_mul]
    exact G.node_face_edge

@[simp] theorem flip_edge : (G.flip d).edge = G.edge := rfl
theorem flip_node_apply (x : D) : (G.flip d).node x = G.node (G.flipSigma d x) := rfl
theorem flip_face_apply (x : D) : (G.flip d).face x = (G.flipSigma d)⁻¹ (G.face x) := rfl

theorem flip_plain (h : G.Plain) : (G.flip d).Plain := ⟨h.edge_edge, h.edge_ne⟩

/-- Pilot hypotheses: two triangular nodes, six distinct darts. -/
structure FlipOK : Prop where
  n1 : G.node (G.fa2 d) = d
  n2 : G.node (G.fb2 d) = G.fed d
  h1 : d ≠ G.fa1 d
  h2 : d ≠ G.fa2 d
  h3 : d ≠ G.fed d
  h4 : d ≠ G.fb1 d
  h5 : d ≠ G.fb2 d
  h6 : G.fa1 d ≠ G.fa2 d
  h7 : G.fa1 d ≠ G.fed d
  h8 : G.fa1 d ≠ G.fb1 d
  h9 : G.fa1 d ≠ G.fb2 d
  h10 : G.fa2 d ≠ G.fed d
  h11 : G.fa2 d ≠ G.fb1 d
  h12 : G.fa2 d ≠ G.fb2 d
  h13 : G.fed d ≠ G.fb1 d
  h14 : G.fed d ≠ G.fb2 d
  h15 : G.fb1 d ≠ G.fb2 d

variable {G d}

/-- Destructure `FlipOK` and close a goal about the six darts by `simp`. -/
macro "fsimp " h:term : tactic => `(tactic| (
  obtain ⟨n1, n2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := $h
  simp only [flipSigma, flipTau, Perm.mul_apply, swap_apply_def, Perm.inv_def]
  simp only [fa1, fa2, fed, fb1, fb2] at n1 n2 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 ⊢
  simp [n1, n2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, Ne.symm h5, Ne.symm h6, Ne.symm h7, Ne.symm h8, Ne.symm h9, Ne.symm h10, Ne.symm h11, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15]))

end FourColor.Hypermap

namespace FourColor.Hypermap
open Equiv Equiv.Perm
variable {D : Type*} [DecidableEq D] {G : Hypermap D} {d : D}

theorem FlipOK.sig_d (h : G.FlipOK d) : G.flipSigma d d = G.fa1 d := by fsimp h
theorem FlipOK.sig_a1 (h : G.FlipOK d) : G.flipSigma d (G.fa1 d) = G.fb2 d := by fsimp h
theorem FlipOK.sig_b2 (h : G.FlipOK d) : G.flipSigma d (G.fb2 d) = d := by fsimp h
theorem FlipOK.sig_a2 (h : G.FlipOK d) : G.flipSigma d (G.fa2 d) = G.fed d := by fsimp h
theorem FlipOK.sig_ed (h : G.FlipOK d) : G.flipSigma d (G.fed d) = G.fb1 d := by fsimp h
theorem FlipOK.sig_b1 (h : G.FlipOK d) : G.flipSigma d (G.fb1 d) = G.fa2 d := by fsimp h
theorem FlipOK.sig_other (h : G.FlipOK d) {x : D} (x0 : x ≠ d) (x1 : x ≠ G.fa1 d)
    (x2 : x ≠ G.fa2 d) (x3 : x ≠ G.fed d) (x4 : x ≠ G.fb1 d) (x5 : x ≠ G.fb2 d) :
    G.flipSigma d x = x := by
  simp [flipSigma, swap_apply_def, x0, x1, x2, x3, x4, x5]

/-! node' values -/
section
variable (h : G.FlipOK d)
include h
theorem FlipOK.nd : (G.flip d).node d = G.fa2 d := by
  rw [flip_node_apply, h.sig_d]; rfl
theorem FlipOK.na2 : (G.flip d).node (G.fa2 d) = G.fb1 d := by
  rw [flip_node_apply, h.sig_a2]; rfl
theorem FlipOK.nb1 : (G.flip d).node (G.fb1 d) = d := by
  rw [flip_node_apply, h.sig_b1]; exact h.n1
theorem FlipOK.ned : (G.flip d).node (G.fed d) = G.fb2 d := by
  rw [flip_node_apply, h.sig_ed]; rfl
theorem FlipOK.nb2 : (G.flip d).node (G.fb2 d) = G.fa1 d := by
  rw [flip_node_apply, h.sig_b2]; rfl
theorem FlipOK.na1 : (G.flip d).node (G.fa1 d) = G.fed d := by
  rw [flip_node_apply, h.sig_a1]; exact h.n2

/-- The six darts are closed under `node`: preimages. -/
theorem FlipOK.node_out {x : D} (x0 : x ≠ d) (x1 : x ≠ G.fa1 d)
    (x2 : x ≠ G.fa2 d) (x3 : x ≠ G.fed d) (x4 : x ≠ G.fb1 d) (x5 : x ≠ G.fb2 d) :
    G.node x ≠ d ∧ G.node x ≠ G.fa1 d ∧ G.node x ≠ G.fa2 d ∧ G.node x ≠ G.fed d ∧
      G.node x ≠ G.fb1 d ∧ G.node x ≠ G.fb2 d := by
  have inj := G.node.injective
  refine ⟨fun e => x2 (inj (e.trans h.n1.symm)), fun e => x0 (inj e),
    fun e => x1 (inj e), fun e => x5 (inj (e.trans h.n2.symm)), fun e => x3 (inj e),
    fun e => x4 (inj e)⟩
end

theorem FlipOK.precubic (h : G.FlipOK d) (hc : G.Precubic) : (G.flip d).Precubic := by
  intro x
  have h3 : ∀ y, (G.flip d).node ((G.flip d).node ((G.flip d).node y)) = y →
      Function.minimalPeriod (G.flip d).node y ≤ 3 := by
    intro y hy
    apply Function.IsPeriodicPt.minimalPeriod_le (by norm_num)
    show (G.flip d).node^[3] y = y
    simpa using hy
  by_cases x0 : x = d
  · subst x0; apply h3; rw [h.nd, h.na2, h.nb1]
  by_cases x1 : x = G.fa1 d
  · subst x1; apply h3; rw [h.na1, h.ned, h.nb2]
  by_cases x2 : x = G.fa2 d
  · subst x2; apply h3; rw [h.na2, h.nb1, h.nd]
  by_cases x3 : x = G.fed d
  · subst x3; apply h3; rw [h.ned, h.nb2, h.na1]
  by_cases x4 : x = G.fb1 d
  · subst x4; apply h3; rw [h.nb1, h.nd, h.na2]
  by_cases x5 : x = G.fb2 d
  · subst x5; apply h3; rw [h.nb2, h.na1, h.ned]
  -- outside the six darts the two node maps agree along the whole orbit
  have key : ∀ n, (G.flip d).node^[n] x = G.node^[n] x ∧
      (G.node^[n] x ≠ d ∧ G.node^[n] x ≠ G.fa1 d ∧ G.node^[n] x ≠ G.fa2 d ∧
        G.node^[n] x ≠ G.fed d ∧ G.node^[n] x ≠ G.fb1 d ∧ G.node^[n] x ≠ G.fb2 d) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, x0, x1, x2, x3, x4, x5⟩
    | succ n ih =>
      obtain ⟨e, y0, y1, y2, y3, y4, y5⟩ := ih
      refine ⟨?_, ?_⟩
      · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, flip_node_apply,
          h.sig_other y0 y1 y2 y3 y4 y5]
      · rw [Function.iterate_succ_apply']; exact h.node_out y0 y1 y2 y3 y4 y5
  have : Function.minimalPeriod (G.flip d).node x = Function.minimalPeriod G.node x := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n; simp only [Function.IsPeriodicPt, Function.IsFixedPt, (key n).1]
  rw [this]; exact hc x

section Counts
variable [Fintype D]

theorem FlipOK.sigma_inv_eq (h : G.FlipOK d) : (G.flipSigma d)⁻¹ =
    swap (G.fed d) (G.fb1 d) * swap (G.fed d) (G.fa2 d) * swap d (G.fa1 d) * swap d (G.fb2 d) := by
  symm; rw [eq_inv_iff_mul_eq_one]
  ext x
  by_cases x0 : x = d; · subst x0; fsimp h
  by_cases x1 : x = G.fa1 d; · subst x1; fsimp h
  by_cases x2 : x = G.fa2 d; · subst x2; fsimp h
  by_cases x3 : x = G.fed d; · subst x3; fsimp h
  by_cases x4 : x = G.fb1 d; · subst x4; fsimp h
  by_cases x5 : x = G.fb2 d; · subst x5; fsimp h
  simp [flipSigma, swap_apply_def, x0, x1, x2, x3, x4, x5]

theorem sameCycle_fixed {f : Perm D} {x y : D} (hx : f x = x) (hs : f.SameCycle x y) : x = y := by
  obtain ⟨i, hi⟩ := hs
  rw [← hi]; exact ((zpow_apply_eq_self_of_apply_eq_self hx) i).symm

theorem FlipOK.face_count (h : G.FlipOK d) (hp : G.Plain) :
    cycleCount (G.flip d).face = cycleCount G.face := by
  have hfe : G.face (G.fed d) = G.fa2 d := by
    have := G.nodeK (G.fa2 d); rw [h.n1] at this; exact this
  have hfd : G.face d = G.fb2 d := by
    have := G.nodeK (G.fb2 d); rw [h.n2] at this
    simpa [fed, hp.edge_edge] using this
  have F := h
  obtain ⟨-, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := F
  show cycleCount ((G.flipSigma d)⁻¹ * G.face) = _
  rw [h.sigma_inv_eq]
  set f1 := swap d (G.fb2 d) * G.face with hf1
  set f2 := swap d (G.fa1 d) * f1 with hf2
  set f3 := swap (G.fed d) (G.fa2 d) * f2 with hf3
  have c1 : cycleCount f1 = cycleCount G.face + 1 :=
    cycleCount_swap_mul_of_sameCycle _ h5 ⟨1, by simp [hfd]⟩
  have f1d : f1 d = d := by simp [hf1, hfd]
  have c2 : cycleCount f2 + 1 = cycleCount f1 :=
    cycleCount_swap_mul_of_not_sameCycle _ h1 (fun hs => h1 (sameCycle_fixed f1d hs))
  have f2e : f2 (G.fed d) = G.fa2 d := by
    simp [hf2, hf1, hfe, swap_apply_def, Ne.symm h2, h12, Ne.symm h6]
  have c3 : cycleCount f3 = cycleCount f2 + 1 :=
    cycleCount_swap_mul_of_sameCycle _ (Ne.symm h10) ⟨1, by simp [f2e]⟩
  have f3e : f3 (G.fed d) = G.fed d := by simp [hf3, f2e]
  have c4 : cycleCount (swap (G.fed d) (G.fb1 d) * f3) + 1 = cycleCount f3 :=
    cycleCount_swap_mul_of_not_sameCycle _ h13 (fun hs => h13 (sameCycle_fixed f3e hs))
  have e : swap (G.fed d) (G.fb1 d) * swap (G.fed d) (G.fa2 d) * swap d (G.fa1 d) *
      swap d (G.fb2 d) * G.face = swap (G.fed d) (G.fb1 d) * f3 := by
    simp only [hf3, hf2, hf1, mul_assoc]
  rw [e]; omega

theorem FlipOK.node_conj (h : G.FlipOK d) :
    (G.flip d).node * G.flipTau d = G.flipTau d * G.node := by
  ext x
  simp only [Perm.mul_apply, flip_node_apply]
  by_cases x0 : x = d
  · subst x0; fsimp h
  by_cases x1 : x = G.fa1 d
  · subst x1; fsimp h
  by_cases x2 : x = G.fa2 d
  · subst x2; fsimp h
  by_cases x3 : x = G.fed d
  · subst x3; fsimp h
  by_cases x4 : x = G.fb1 d
  · subst x4; fsimp h
  by_cases x5 : x = G.fb2 d
  · subst x5; fsimp h
  obtain ⟨y0, y1, y2, y3, y4, y5⟩ := h.node_out x0 x1 x2 x3 x4 x5
  have t1 : G.flipTau d x = x := by simp [flipTau, swap_apply_def, x1, x2, x4, x5]
  have t2 : G.flipTau d (G.node x) = G.node x := by
    simp [flipTau, swap_apply_def, y1, y2, y4, y5]
  rw [t1, t2, h.sig_other x0 x1 x2 x3 x4 x5]

theorem FlipOK.node_count (h : G.FlipOK d) :
    cycleCount (G.flip d).node = cycleCount G.node := by
  have e : (G.flip d).node = G.flipTau d * G.node * (G.flipTau d)⁻¹ := by
    rw [← h.node_conj, mul_inv_cancel_right]
  rw [e, cycleCount_conj]


/-- One of the six darts touched by the flip. -/
def Six (G : Hypermap D) (d x : D) : Prop :=
  x = d ∨ x = G.fa1 d ∨ x = G.fa2 d ∨ x = G.fed d ∨ x = G.fb1 d ∨ x = G.fb2 d

theorem FlipOK.sig_cases (h : G.FlipOK d) (x : D) :
    G.flipSigma d x = x ∨ (G.Six d x ∧ G.Six d (G.flipSigma d x)) := by
  unfold Six
  by_cases x0 : x = d; · subst x0; right; rw [h.sig_d]; simp
  by_cases x1 : x = G.fa1 d; · subst x1; right; rw [h.sig_a1]; simp
  by_cases x2 : x = G.fa2 d; · subst x2; right; rw [h.sig_a2]; simp
  by_cases x3 : x = G.fed d; · subst x3; right; rw [h.sig_ed]; simp
  by_cases x4 : x = G.fb1 d; · subst x4; right; rw [h.sig_b1]; simp
  by_cases x5 : x = G.fb2 d; · subst x5; right; rw [h.sig_b2]; simp
  left; exact h.sig_other x0 x1 x2 x3 x4 x5

open Relation in
theorem eqvGen_lift {r s : D → D → Prop} (hrs : ∀ x y, r x y → EqvGen s x y) {x y : D}
    (h : EqvGen r x y) : EqvGen s x y := by
  induction h with
  | rel a b hab => exact hrs a b hab
  | refl a => exact EqvGen.refl a
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

open Relation in
theorem six_conn {R : D → D → Prop} {S : D → Prop} {d : D} (hH : ∀ x, S x → EqvGen R x d)
    {x y : D} (hx : S x) (hy : S y) : EqvGen R x y :=
  EqvGen.trans _ _ _ (hH x hx) (EqvGen.symm _ _ (hH y hy))

open Relation in
theorem FlipOK.six_G (h : G.FlipOK d) : ∀ x, G.Six d x → EqvGen G.GLink x d := by
  have L : ∀ x, EqvGen G.GLink (G.node x) x := fun x => EqvGen.symm _ _ (EqvGen.rel _ _ (G.glink_node x))
  have dEd : EqvGen G.GLink (G.fed d) d := EqvGen.symm _ _ (EqvGen.rel _ _ (G.glink_edge d))
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact EqvGen.refl _
  · exact L d
  · exact EqvGen.trans _ _ _ (L (G.fa1 d)) (L d)
  · exact dEd
  · exact EqvGen.trans _ _ _ (L (G.fed d)) dEd
  · exact EqvGen.trans _ _ _ (L (G.fb1 d)) (EqvGen.trans _ _ _ (L (G.fed d)) dEd)

open Relation in
theorem FlipOK.six_G' (h : G.FlipOK d) : ∀ x, G.Six d x → EqvGen (G.flip d).GLink x d := by
  have L : ∀ x, EqvGen (G.flip d).GLink ((G.flip d).node x) x :=
    fun x => EqvGen.symm _ _ (EqvGen.rel _ _ ((G.flip d).glink_node x))
  have dEd : EqvGen (G.flip d).GLink (G.fed d) d :=
    EqvGen.symm _ _ (EqvGen.rel _ _ ((G.flip d).glink_edge d))
  have a2 : EqvGen (G.flip d).GLink (G.fa2 d) d := by have := L d; rwa [h.nd] at this
  have b2 : EqvGen (G.flip d).GLink (G.fb2 d) d := by
    have := L (G.fed d); rw [h.ned] at this; exact EqvGen.trans _ _ _ this dEd
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact EqvGen.refl _
  · have := L (G.fb2 d); rw [h.nb2] at this; exact EqvGen.trans _ _ _ this b2
  · exact a2
  · exact dEd
  · have := L (G.fa2 d); rw [h.na2] at this; exact EqvGen.trans _ _ _ this a2
  · exact b2

open Relation in
theorem FlipOK.gcomp_eq (h : G.FlipOK d) : (G.flip d).gcompSetoid = G.gcompSetoid := by
  have ai : ∀ y, G.flipSigma d ((G.flipSigma d)⁻¹ y) = y := fun y => by simp
  have sG : ∀ y, EqvGen G.GLink y (G.flipSigma d y) := fun y => by
    rcases h.sig_cases y with e | ⟨hy, hs⟩
    · rw [e]; exact EqvGen.refl _
    · exact six_conn h.six_G hy hs
  have sG' : ∀ y, EqvGen (G.flip d).GLink y (G.flipSigma d y) := fun y => by
    rcases h.sig_cases y with e | ⟨hy, hs⟩
    · rw [e]; exact EqvGen.refl _
    · exact six_conn h.six_G' hy hs
  have sinv : ∀ {R : D → D → Prop}, (∀ y, EqvGen R y (G.flipSigma d y)) →
      ∀ y, EqvGen R y ((G.flipSigma d)⁻¹ y) := fun hR y => by
    have := hR ((G.flipSigma d)⁻¹ y); rw [ai] at this
    exact EqvGen.symm _ _ this
  apply Setoid.ext
  intro a b
  show EqvGen _ a b ↔ EqvGen _ a b
  constructor
  · apply eqvGen_lift
    rintro x y (e | e | e) <;> subst e
    · exact EqvGen.rel _ _ (G.glink_edge x)
    · exact EqvGen.trans _ _ _ (sG x) (EqvGen.rel _ _ (G.glink_node _))
    · exact EqvGen.trans _ _ _ (EqvGen.rel _ _ (G.glink_face x)) (sinv sG _)
  · apply eqvGen_lift
    rintro x y (e | e | e) <;> subst e
    · exact EqvGen.rel _ _ ((G.flip d).glink_edge x)
    · have := EqvGen.rel _ _ ((G.flip d).glink_node ((G.flipSigma d)⁻¹ x))
      rw [flip_node_apply, ai] at this
      exact EqvGen.trans _ _ _ (sinv sG' x) this
    · have := EqvGen.rel _ _ ((G.flip d).glink_face x)
      rw [flip_face_apply] at this
      refine EqvGen.trans _ _ _ this ?_
      have := sG' ((G.flipSigma d)⁻¹ (G.face x)); rwa [ai] at this

theorem FlipOK.planar_iff (h : G.FlipOK d) (hp : G.Plain) : (G.flip d).Planar ↔ G.Planar := by
  have hc : (G.flip d).compCount = G.compCount := by
    unfold compCount; rw [h.gcomp_eq]
  unfold Planar genus EulerLhs EulerRhs
  rw [hc, h.node_count, h.face_count hp, flip_edge]


/-! ### Faces: the flip moves `d` into the face of `a1` and `ed` into the face of `b1`. -/

/-- Moving `z` (with `g z = a`) out of its cycle and in front of `b`. -/
theorem skipFun_move {g : Perm D} {z a b : D} (hz : g z = a) (az : a ≠ z) (bz : b ≠ z)
    (ab : a ≠ b) (x : D) (hx : x ≠ z) :
    skipFun g z x = skipFun (swap z b * swap z a * g) z x := by
  unfold skipFun
  simp only [Perm.mul_apply]
  by_cases g0 : g x = z
  · simp [g0, hz, swap_apply_def, az, ab]
  by_cases g1 : g x = a
  · exact absurd (g.injective (g1.trans hz.symm)) hx
  by_cases g2 : g x = b
  · simp [g2, hz, swap_apply_def, bz, Ne.symm bz, ab, Ne.symm ab, az]
  · simp [g0, g1, g2, hz, swap_apply_def, Ne.symm g0]

theorem sameCycle_of_skipFun {f g : Perm D} {z : D} (hfg : ∀ x, x ≠ z → skipFun f z x = skipFun g z x)
    {x y : D} (hx : x ≠ z) (hy : y ≠ z) : f.SameCycle x y ↔ g.SameCycle x y := by
  have e : skip f z = skip g z := by
    ext u; simp only [skip_val]; exact hfg u.val u.2
  rw [← sameCycle_skip f z ⟨x, hx⟩ ⟨y, hy⟩, ← sameCycle_skip g z ⟨x, hx⟩ ⟨y, hy⟩, e]

theorem FlipOK.cface_iff (h : G.FlipOK d) (hp : G.Plain) {x y : D}
    (x0 : x ≠ d) (x3 : x ≠ G.fed d) (y0 : y ≠ d) (y3 : y ≠ G.fed d) :
    (G.flip d).CFace x y ↔ G.CFace x y := by
  have hfe : G.face (G.fed d) = G.fa2 d := by
    have := G.nodeK (G.fa2 d); rw [h.n1] at this; exact this
  have hfd : G.face d = G.fb2 d := by
    have := G.nodeK (G.fb2 d); rw [h.n2] at this
    simpa [fed, hp.edge_edge] using this
  have F := h
  obtain ⟨-, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := F
  have f2e : (swap d (G.fa1 d) * swap d (G.fb2 d) * G.face) (G.fed d) = G.fa2 d := by
    simp [hfe, swap_apply_def, Ne.symm h2, h12, Ne.symm h6]
  have ef : (G.flip d).face = swap (G.fed d) (G.fb1 d) * swap (G.fed d) (G.fa2 d) *
      (swap d (G.fa1 d) * swap d (G.fb2 d) * G.face) := by
    show (G.flipSigma d)⁻¹ * G.face = _
    rw [h.sigma_inv_eq]; simp only [mul_assoc]
  change (G.flip d).face.SameCycle x y ↔ G.face.SameCycle x y
  rw [ef, ← sameCycle_of_skipFun (skipFun_move f2e h10 (Ne.symm h13) h11) x3 y3,
    ← sameCycle_of_skipFun (skipFun_move hfd (Ne.symm h5) (Ne.symm h1) (Ne.symm h9)) x0 y0]

theorem FlipOK.bridgeless (h : G.FlipOK d) (hp : G.Plain) (hb : G.Bridgeless)
    (hab : ¬ G.CFace (G.fa1 d) (G.fb1 d)) : (G.flip d).Bridgeless := by
  have F := h
  obtain ⟨-, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := F
  have hfe : G.face (G.fed d) = G.fa2 d := by
    have := G.nodeK (G.fa2 d); rw [h.n1] at this; exact this
  have hfd : G.face d = G.fb2 d := by
    have := G.nodeK (G.fb2 d); rw [h.n2] at this
    simpa [fed, hp.edge_edge] using this
  -- flipped face values at d and ed
  have fd' : (G.flip d).face d = G.fa1 d := by
    rw [flip_face_apply, hfd, Perm.inv_eq_iff_eq, h.sig_a1]
  have fe' : (G.flip d).face (G.fed d) = G.fb1 d := by
    rw [flip_face_apply, hfe, Perm.inv_eq_iff_eq, h.sig_b1]
  intro x hx
  by_cases x0 : x = d
  · subst x0
    rw [flip_edge, show G.edge x = G.fed x from rfl] at hx
    change (G.flip x).face.SameCycle _ _ at hx
    rw [← Perm.sameCycle_apply_left, fd',
      ← Perm.sameCycle_apply_right, fe'] at hx
    exact hab ((h.cface_iff hp (Ne.symm h1) h7 h4.symm (Ne.symm h13)).mp hx)
  by_cases x3 : x = G.fed d
  · subst x3
    rw [flip_edge, show G.edge (G.fed d) = d from hp.edge_edge d] at hx
    change (G.flip d).face.SameCycle _ _ at hx
    rw [← Perm.sameCycle_apply_left, fe',
      ← Perm.sameCycle_apply_right, fd'] at hx
    exact hab ((h.cface_iff hp h4.symm (Ne.symm h13) (Ne.symm h1) h7).mp hx).symm
  have e0 : G.edge x ≠ d := fun e => x3 (by rw [← hp.edge_edge x, e]; rfl)
  have e3 : G.edge x ≠ G.fed d := fun e => x0 (G.edge.injective e)
  rw [flip_edge, h.cface_iff hp x0 x3 e0 e3] at hx
  exact hb x hx


/-- **The flip keeps the port's standing hypotheses.** -/
theorem FlipOK.pbpp (h : G.FlipOK d) (hG : G.PlanarBridgelessPlainPrecubic)
    (hab : ¬ G.CFace (G.fa1 d) (G.fb1 d)) : (G.flip d).PlanarBridgelessPlainPrecubic where
  base :=
    { base := { planar := (h.planar_iff hG.base.plain).2 hG.base.base.planar
                bridgeless := h.bridgeless hG.base.plain hG.base.base.bridgeless hab }
      plain := flip_plain _ _ hG.base.plain }
  precubic := h.precubic hG.precubic

end Counts
end FourColor.Hypermap

#print axioms FourColor.Hypermap.FlipOK.pbpp

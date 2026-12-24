module

public import FCT.Rings
public import FCT.Place

@[expose] public section

/-!
# Face facts for multi-edge contracts

`tri3`: if three distinct faces pairwise share edges, the third face sits at one end of any of
the three edges (from `tri_node` and `one_edge`). Together with `one_edge` ("two faces share at
most one edge") this decides distinctness of configuration faces at distance at most three
in a minimal counterexample.
The distance-three witness idea is inspired by Harry Wang's Lean proof of the four color
theorem (ring vertices of every configuration pairwise at distance at most three); no code was
taken from it.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function

universe u

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D}

omit [DecidableEq D] in
theorem e_sc (z : D) : G.f.SameCycle (G.e z) (G.n.symm z) := by
  rw [← f_e']; exact sc_f _

omit [DecidableEq D] [Finite D] in
theorem node_rel (hc : G.Cubic) {y u v : D} (hu : u = y ∨ u = G.n y ∨ u = G.n.symm y)
    (hv : v = y ∨ v = G.n y ∨ v = G.n.symm y) (hne : u ≠ v) : v = G.n u ∨ v = G.n.symm u := by
  rcases hu with h | h | h <;> rcases hv with h' | h' | h' <;>
    first
    | exact absurd (h.trans h'.symm) hne
    | (left; simp [h, h', nn_eq hc]; done)
    | (right; simp [h, h', ninv2 hc])

/-- **Three faces sharing edges pairwise meet at a node** at an end of the edge `x`. -/
theorem tri3 (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable) {a x b : D}
    (h1 : G.f.SameCycle (G.e a) x) (h2 : G.f.SameCycle (G.e x) b)
    (h3 : G.f.SameCycle (G.e b) a)
    (dax : ¬ G.f.SameCycle a x) (dxb : ¬ G.f.SameCycle x b) (dba : ¬ G.f.SameCycle b a) :
    G.f.SameCycle a (G.n x) ∨ G.f.SameCycle a (G.n (G.e x)) := by
  set xs : ℕ → D := fun i => if i = 0 then a else if i = 1 then x else b with hxs
  have x0 : xs 0 = a := by simp [hxs]
  have x1 : xs 1 = x := by simp [hxs]
  have x2 : xs 2 = b := by simp [hxs]
  have hF : ∀ i j, i < 3 → j < 3 → G.f.SameCycle (xs i) (xs j) → i = j := by
    intro i j hi hj h
    have dax' : ¬ G.f.SameCycle x a := fun h => dax h.symm
    have dxb' : ¬ G.f.SameCycle b x := fun h => dxb h.symm
    have dba' : ¬ G.f.SameCycle a b := fun h => dba h.symm
    interval_cases i <;> interval_cases j <;> simp only [x0, x1, x2] at h <;>
      first | rfl | contradiction
  have hR : ∀ i, i < 3 → G.f.SameCycle (G.e (xs i)) (xs ((i + 1) % 3)) := by
    intro i hi
    interval_cases i
    · simpa [x0, x1] using h1
    · simpa [x1, x2] using h2
    · simpa [x2, x0] using h3
  have hX : ∀ i j, i < 3 → j < 3 → (xs i = xs j ∨ xs i = G.e (xs j)) → i = j := by
    intro i j hi hj h
    rcases h with h | h
    · exact hF i j hi hj (h ▸ Perm.SameCycle.refl _ _)
    · have hij : i = (j + 1) % 3 := hF _ _ hi (Nat.mod_lt _ (by omega)) (h ▸ hR j hj)
      have he : G.e (xs i) = xs j := by rw [h, (hp _).1]
      have hji : j = (i + 1) % 3 :=
        hF _ _ hj (Nat.mod_lt _ (by omega)) (he ▸ hR i hi)
      subst hij
      interval_cases j <;> simp at hji
  obtain ⟨y, hy⟩ := tri_node hp hP hb hmin hc hn hnc hX hF hR
  have pick : ∀ j < 3, ∃ w, (w = y ∨ w = G.n y ∨ w = G.n.symm y) ∧ G.f.SameCycle (xs j) w := by
    intro j hj
    rcases hy j hj with h | h | h
    · exact ⟨y, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h⟩
    · exact ⟨_, Or.inr (Or.inr rfl), h⟩
  obtain ⟨wA, hwA, sA⟩ := pick 0 (by omega)
  obtain ⟨wB, hwB, sB⟩ := pick 1 (by omega)
  obtain ⟨wC, hwC, sC⟩ := pick 2 (by omega)
  rw [x0] at sA; rw [x1] at sB; rw [x2] at sC
  have nAB : wA ≠ wB := fun h => dax (sA.trans (h ▸ sB.symm))
  have nBC : wB ≠ wC := fun h => dxb (sB.trans (h ▸ sC.symm))
  have nAC : wA ≠ wC := fun h => dba (sC.trans (h ▸ sA.symm))
  have hxe : G.f.SameCycle x (G.e (G.e x)) := by rw [(hp x).1]
  rcases node_rel hc hwB hwC nBC with hCB | hCB
  · -- `wC = n wB`, so `wB = n⁻¹ wC`: the edge at `wC` is `e x`
    have hBC : wB = G.n.symm wC := by rw [hCB]; simp
    have hw : wC = G.e x := by
      refine one_edge hp hP hb hmin hc hn hnc (sC.symm.trans h2.symm) ?_
      have := e_sc (G := G) wC
      rw [← hBC] at this
      exact this.trans (sB.symm.trans hxe)
    rcases node_rel hc hwC hwA nAC.symm with hA | hA
    · right; rw [← hw]; exact hA ▸ sA
    · exact absurd (hA.trans hBC.symm) nAB
  · -- `wC = n⁻¹ wB`: the edge at `wB` is `x`
    have hw : wB = x := by
      refine one_edge hp hP hb hmin hc hn hnc sB.symm ?_
      have := e_sc (G := G) wB
      rw [← hCB] at this
      exact this.trans (sC.symm.trans h2.symm)
    rcases node_rel hc hwB hwA nAB.symm with hA | hA
    · left; rw [← hw]; exact hA ▸ sA
    · exact absurd (hA.trans hCB.symm) nAC

/-- `quad_chord` with the edge-distinctness hypothesis derived from distinct faces. -/
theorem quad4 (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow)
    (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable) {x : ℕ → D}
    (hF : ∀ i j, i < 4 → j < 4 → G.f.SameCycle (x i) (x j) → i = j)
    (hR : ∀ i, i < 4 → G.f.SameCycle (G.e (x i)) (x ((i + 1) % 4))) :
    RAdj G x 0 2 ∨ RAdj G x 1 3 := by
  have hX : ∀ i j, i < 4 → j < 4 → (x i = x j ∨ x i = G.e (x j)) → i = j := by
    intro i j hi hj h
    rcases h with h | h
    · exact hF i j hi hj (h ▸ Perm.SameCycle.refl _ _)
    · have hij : i = (j + 1) % 4 := hF _ _ hi (Nat.mod_lt _ (by omega)) (h ▸ hR j hj)
      have he : G.e (x i) = x j := by rw [h, (hp _).1]
      have hji : j = (i + 1) % 4 :=
        hF _ _ hj (Nat.mod_lt _ (by omega)) (he ▸ hR i hi)
      subst hij
      interval_cases j <;> simp at hji
  exact quad_chord hp hP hb hmin hc hn hnc hX hF hR

end FCT.Map

namespace FCT.Dred.Conf

variable (C : Conf)

/-- `y'` is reached from `y` by face steps through inner darts. -/
def fpath : ℕ → ℕ → ℕ → Bool
  | 0, y, y' => y == y'
  | i + 1, y, y' => y == y' || (C.inner y && fpath i (C.fC y) y')

def sameF (y y' : ℕ) : Bool := Nat.beq (C.face y) (C.face y') && decide (y < C.m) && decide (y' < C.m) &&
  (C.fpath C.m y y' || C.fpath C.m y' y)

/-- Two darts on different faces, one of them a kernel face. -/
def kernelNe (s t : ℕ) : Bool := decide (s < C.m) && decide (t < C.m) &&
  ((decide (C.k ≤ C.face s) && C.face t != C.face s) ||
   (decide (C.k ≤ C.face t) && C.face s != C.face t))

def known (prior : List (ℕ × ℕ)) (s t : ℕ) : Bool :=
  C.kernelNe s t || prior.any (fun uv => (C.sameF s uv.1 && C.sameF t uv.2) ||
    (C.sameF s uv.2 && C.sameF t uv.1))

/-- No edge leads from the inner face of `r` to the face of `r'`. -/
def apart (prior : List (ℕ × ℕ)) (r r' : ℕ) : Bool :=
  decide (r < C.m) && decide (C.k ≤ C.face r) && (List.range C.m).all (fun d => C.face d != C.face r || C.known prior (C.ni d) r')

/-- One distinctness fact `(u, v)` with its justification: `[0]` kernel, `[1, d1, d2]` two
edges of one face (`one_edge`), `[2, p, x, q]` a triangle of faces (`tri3`), `[3, p, x, y, q]` a ring of four faces without a chord
(`no_quad`). -/
def factOK (prior : List (ℕ × ℕ)) (u v : ℕ) (j : List ℕ) : Bool :=
  decide (u < C.m) && decide (v < C.m) &&
  match j with
  | [0] => C.kernelNe u v
  | [1, d1, d2] => decide (d1 < C.m) && decide (d2 < C.m) && d1 != d2 && C.sameF d1 d2 &&
      C.sameF u (C.ni d1) && C.sameF v (C.ni d2)
  | [2, p, x, q] => decide (p < C.m) && decide (x < C.m) && decide (q < C.m) && C.inner x &&
      C.sameF u p && C.sameF q v && C.sameF (C.ni p) x && C.sameF (C.ni x) (C.ni q) &&
      C.known prior p x && C.known prior x (C.ni q) && C.known prior (C.ni q) p &&
      C.known prior p (C.nC x) && C.known prior p (C.nC (C.eC x))
  | [3, p, x, y, q] => decide (p < C.m) && decide (x < C.m) && decide (y < C.m) && decide (q < C.m) &&
      C.sameF u p && C.sameF q v && C.sameF (C.ni p) x && C.sameF (C.ni x) y && C.sameF (C.ni y) (C.ni q) &&
      C.known prior p x && C.known prior p y && C.known prior p (C.ni q) && C.known prior x y && C.known prior x (C.ni q) &&
      C.known prior y (C.ni q) && C.apart prior y p && C.apart prior x (C.ni q)
  | _ => false

def factsOK : List (ℕ × ℕ) → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | prior, (u, v, j) :: fs => C.factOK prior u v j && factsOK (prior ++ [(u, v)]) fs

/-- No edge between the faces of `pu` and `pv`: a triangle with a face `K` that meets both. -/
def naOK (prior : List (ℕ × ℕ)) (pu pv px qv : ℕ) : Bool :=
  decide (pu < C.m) && decide (pv < C.m) && decide (px < C.m) && decide (qv < C.m) &&
  C.inner px && C.sameF pu px && C.sameF pv qv && C.sameF (C.ni px) (C.ni qv) &&
  C.known prior pv px && C.known prior px (C.ni qv) && C.known prior (C.ni qv) pv &&
  C.known prior pv (C.nC px) && C.known prior pv (C.nC (C.eC px))

end FCT.Dred.Conf

namespace FCT.Map

open Equiv Function FCT.Dred

universe u

variable {D : Type} [DecidableEq D] [Finite D] {G : Map D} {C : Conf}

theorem phi_ni (S : C.Spec) (o : Occ C G) {y : ℕ} (hy : y < C.m) :
    G.n.symm (o.φ y) = o.φ (C.ni y) := by
  apply G.n.injective; simp only [Equiv.apply_symm_apply]
  rw [o.hn _ (S.ni_lt y hy), S.n_ni y hy]

theorem f_phi (hp : G.Plain) (S : C.Spec) (o : Occ C G) {y : ℕ} (hy : y < C.m)
    (hi : C.inner y = true) : G.f (o.φ y) = o.φ (C.fC y) := by
  have h := f_e' (G := G) (G.e (o.φ y))
  rw [(hp _).1] at h
  rw [h, o.he _ hy hi, phi_ni S o (S.eC_lt y hy)]
  rfl

theorem fC_lt (S : C.Spec) {y : ℕ} (hy : y < C.m) : C.fC y < C.m :=
  S.ni_lt _ (S.eC_lt y hy)

theorem fpath_sound (hp : G.Plain) (S : C.Spec) (o : Occ C G) :
    ∀ i y y', y < C.m → C.fpath i y y' = true → G.f.SameCycle (o.φ y) (o.φ y')
  | 0, y, y', _, h => by
    simp only [Conf.fpath, beq_iff_eq] at h; subst h; exact Perm.SameCycle.refl _ _
  | i + 1, y, y', hy, h => by
    simp only [Conf.fpath, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨hi, h⟩
    · subst h; exact Perm.SameCycle.refl _ _
    · have := fpath_sound hp S o i _ _ (fC_lt S hy) h
      rw [← f_phi hp S o hy hi] at this
      exact (sc_f _).trans this

theorem sameF_sound (hp : G.Plain) (S : C.Spec) (o : Occ C G) {y y' : ℕ}
    (h : C.sameF y y' = true) : G.f.SameCycle (o.φ y) (o.φ y') := by
  simp only [Conf.sameF, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨-, h1⟩, h2⟩, h | h⟩ := h
  · exact fpath_sound hp S o _ _ _ h1 h
  · exact (fpath_sound hp S o _ _ _ h2 h).symm

theorem kernel_inner (S : C.Spec) {y : ℕ} (hy : y < C.m) (hk : C.k ≤ C.face y) :
    C.inner y = true := by
  by_contra h
  simp only [Bool.not_eq_true] at h
  obtain ⟨i, hi, rfl⟩ := S.cut_ring y hy h
  rw [S.ring_face i hi] at hk; omega

/-- The face of a kernel dart is the image of its configuration face. -/
theorem kernel_orbit (hp : G.Plain) (S : C.Spec) (o : Occ C G) :
    ∀ (i : ℕ) {y : ℕ}, y < C.m → C.k ≤ C.face y →
      ∃ y', y' < C.m ∧ C.face y' = C.face y ∧ (G.f ^ i) (o.φ y) = o.φ y'
  | 0, y, hy, _ => ⟨y, hy, rfl, rfl⟩
  | i + 1, y, hy, hk => by
    have hi := kernel_inner S hy hk
    obtain ⟨y', h1, h2, h3⟩ := kernel_orbit hp S o i (fC_lt S hy)
      (by rw [S.face_f y hy hi]; exact hk)
    refine ⟨y', h1, h2.trans (S.face_f y hy hi), ?_⟩
    rw [pow_succ, Perm.mul_apply, f_phi hp S o hy hi, h3]

theorem kernelNe_sound (hp : G.Plain) (S : C.Spec) (o : Occ C G) {s t : ℕ}
    (h : C.kernelNe s t = true) : ¬ G.f.SameCycle (o.φ s) (o.φ t) := by
  simp only [Conf.kernelNe, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hs, ht⟩, ⟨hk, hne⟩ | ⟨hk, hne⟩⟩ := h
  · intro hsc
    obtain ⟨i, hi⟩ := hsc.exists_nat_pow_eq
    obtain ⟨y', h1, h2, h3⟩ := kernel_orbit hp S o i hs hk
    rw [hi] at h3
    have := o.inj _ ht _ h1 h3
    subst this; exact hne h2
  · intro hsc
    obtain ⟨i, hi⟩ := hsc.symm.exists_nat_pow_eq
    obtain ⟨y', h1, h2, h3⟩ := kernel_orbit hp S o i ht hk
    rw [hi] at h3
    have := o.inj _ hs _ h1 h3
    subst this; exact hne h2

theorem known_sound (hp : G.Plain) (S : C.Spec) (o : Occ C G) {prior : List (ℕ × ℕ)}
    (hpr : ∀ uv ∈ prior, ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2)) {s t : ℕ}
    (h : C.known prior s t = true) : ¬ G.f.SameCycle (o.φ s) (o.φ t) := by
  simp only [Conf.known, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨uv, huv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact kernelNe_sound hp S o h
  · intro hsc
    exact hpr uv huv (((sameF_sound hp S o h1).symm.trans hsc).trans (sameF_sound hp S o h2))
  · intro hsc
    exact hpr uv huv (((sameF_sound hp S o h2).symm.trans hsc.symm).trans
      (sameF_sound hp S o h1))

section Good

variable (hG : Good G) (S : C.Spec) (o : Occ C G)
include hG S

theorem apart_sound {prior : List (ℕ × ℕ)} (hpr : ∀ uv ∈ prior, ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2)) {r r' : ℕ}
    (h : C.apart prior r r' = true) {z : D} (hz : G.f.SameCycle z (o.φ r)) (hez : G.f.SameCycle (G.e z) (o.φ r')) : False := by
  simp only [Conf.apart, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hr, hkr⟩, hall⟩ := h
  obtain ⟨i, hi⟩ := hz.symm.exists_nat_pow_eq
  obtain ⟨d, hd, hfd, hφ⟩ := kernel_orbit hG.hp S o i hr hkr
  rw [hi] at hφ
  subst hφ
  refine known_sound hG.hp S o hpr ((hall d hd).resolve_left (· hfd)) ?_
  have := e_sc (G := G) (o.φ d)
  rw [phi_ni S o hd] at this
  exact this.symm.trans hez

/-- A ring of four different faces of the configuration needs a chord: `y` next to `a`, or `x` next to `b`. -/
theorem no_quad {prior : List (ℕ × ℕ)} (hpr : ∀ uv ∈ prior, ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2)) {a x y b : ℕ} {d₀ d₁ d₂ d₃ : D}
    (f0 : G.f.SameCycle d₀ (o.φ a)) (f1 : G.f.SameCycle d₁ (o.φ x)) (f2 : G.f.SameCycle d₂ (o.φ y)) (f3 : G.f.SameCycle d₃ (o.φ b))
    (r0 : G.f.SameCycle (G.e d₀) d₁) (r1 : G.f.SameCycle (G.e d₁) d₂) (r2 : G.f.SameCycle (G.e d₂) d₃) (r3 : G.f.SameCycle (G.e d₃) d₀)
    (hk : C.known prior a x = true ∧ C.known prior a y = true ∧ C.known prior a b = true ∧ C.known prior x y = true ∧
      C.known prior x b = true ∧ C.known prior y b = true)
    (hya : C.apart prior y a = true) (hxb : C.apart prior x b = true) : False := by
  have hp := hG.hp
  have KN := fun {s t : ℕ} (h : C.known prior s t = true) => known_sound hp S o hpr h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hk
  let ds : ℕ → D | 0 => d₀ | 1 => d₁ | 2 => d₂ | _ => d₃
  have hF : ∀ i j, i < 4 → j < 4 → G.f.SameCycle (ds i) (ds j) → i = j := by
    intro i j hi hj hij
    interval_cases i <;> interval_cases j <;> first
      | rfl
      | exact absurd (f0.symm.trans (.trans hij f1)) (KN k1)
      | exact absurd (f0.symm.trans (.trans hij f2)) (KN k2)
      | exact absurd (f0.symm.trans (.trans hij f3)) (KN k3)
      | exact absurd (f1.symm.trans (.trans hij f2)) (KN k4)
      | exact absurd (f1.symm.trans (.trans hij f3)) (KN k5)
      | exact absurd (f2.symm.trans (.trans hij f3)) (KN k6)
      | exact absurd (f1.symm.trans (.trans hij f0)).symm (KN k1)
      | exact absurd (f2.symm.trans (.trans hij f0)).symm (KN k2)
      | exact absurd (f3.symm.trans (.trans hij f0)).symm (KN k3)
      | exact absurd (f2.symm.trans (.trans hij f1)).symm (KN k4)
      | exact absurd (f3.symm.trans (.trans hij f1)).symm (KN k5)
      | exact absurd (f3.symm.trans (.trans hij f2)).symm (KN k6)
  have hR : ∀ i, i < 4 → G.f.SameCycle (G.e (ds i)) (ds ((i + 1) % 4)) := by
    intro i hi
    interval_cases i
    exacts [r0, r1, r2, r3]
  rcases quad4 (x := ds) hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc hF hR with ⟨d, h0, h2⟩ | ⟨d, h1, h3⟩
  · exact apart_sound hG S o hpr hya (z := G.e d) (h2.symm.trans f2) (by rw [(hp d).1]; exact h0.symm.trans f0)
  · exact apart_sound hG S o hpr hxb (h1.symm.trans f1) (h3.symm.trans f3)

theorem factOK_sound {prior : List (ℕ × ℕ)}
    (hpr : ∀ uv ∈ prior, ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2)) {u v : ℕ} {j : List ℕ}
    (h : C.factOK prior u v j = true) : ¬ G.f.SameCycle (o.φ u) (o.φ v) := by
  have hp := hG.hp
  have KN := fun {s t : ℕ} (h : C.known prior s t = true) => known_sound hp S o hpr h
  have SF := fun {s t : ℕ} (h : C.sameF s t = true) => sameF_sound hp S o h
  unfold Conf.factOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hu, hv⟩, h⟩ := h
  match j, h with
  | [0], h => exact kernelNe_sound hp S o h
  | [1, d1, d2], h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, hne⟩, hs⟩, hu1⟩, hv2⟩ := h
    intro hsc
    apply hne
    apply o.inj _ h1 _ h2
    refine one_edge hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc (SF hs) ?_
    have e1 := e_sc (G := G) (o.φ d1)
    have e2 := e_sc (G := G) (o.φ d2)
    rw [phi_ni S o h1] at e1; rw [phi_ni S o h2] at e2
    exact e1.trans ((SF hu1).symm.trans (hsc.trans ((SF hv2).trans e2.symm)))
  | [2, p, x, q], h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp', hx⟩, hq⟩, hi⟩, hup⟩, hqv⟩, hpx⟩, hxq⟩, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩ := h
    intro hsc
    have ex := e_sc (G := G) (o.φ x)
    rw [phi_ni S o hx] at ex
    have eq' := e_sc (G := G) (o.φ q)
    rw [phi_ni S o hq] at eq'
    have ep := e_sc (G := G) (o.φ p)
    rw [phi_ni S o hp'] at ep
    rcases tri3 hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc (a := o.φ p) (x := o.φ x)
      (b := G.e (o.φ q)) (ep.trans (SF hpx)) (ex.trans ((SF hxq).trans eq'.symm))
      (by rw [(hp _).1]; exact (SF hqv).trans (hsc.symm.trans (SF hup)))
      (KN k1) (fun h' => KN k2 (h'.trans eq')) (fun h' => KN k3 (eq'.symm.trans h'))
      with h' | h'
    · rw [o.hn _ hx] at h'; exact KN k4 h'
    · rw [o.he _ hx hi, o.hn _ (S.eC_lt x hx)] at h'; exact KN k5 h'

  | [3, p, x, y, q], h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp', hx⟩, hy⟩, hq⟩, hup⟩, hqv⟩, hpx⟩, hxy⟩, hyq⟩, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, a1⟩, a2⟩ := h
    intro hsc
    have E := fun {t : ℕ} (ht : t < C.m) => (phi_ni S o ht) ▸ e_sc (G := G) (o.φ t)
    exact no_quad hG S o hpr (d₃ := G.e (o.φ q)) (.refl _ _) (.refl _ _) (.refl _ _) (E hq) ((E hp').trans (SF hpx)) ((E hx).trans (SF hxy))
      ((E hy).trans ((SF hyq).trans (E hq).symm)) (by rw [(hp _).1]; exact (SF hqv).trans (hsc.symm.trans (SF hup)))
      ⟨k1, k2, k3, k4, k5, k6⟩ a1 a2

theorem factsOK_sound : ∀ (fs : List (ℕ × ℕ × List ℕ)) (prior : List (ℕ × ℕ)),
    (∀ uv ∈ prior, ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2)) → C.factsOK prior fs = true →
    ∀ uv ∈ prior ++ fs.map (fun f => (f.1, f.2.1)), ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2)
  | [], prior, hpr, _ => by simpa using hpr
  | (u, v, j) :: fs, prior, hpr, h => by
    simp only [Conf.factsOK, Bool.and_eq_true] at h
    have h1 := factOK_sound hG S o hpr h.1
    have hpr' : ∀ uv ∈ prior ++ [(u, v)], ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2) := by
      intro uv huv
      rcases List.mem_append.1 huv with h' | h'
      · exact hpr uv h'
      · simp only [List.mem_singleton] at h'; subst h'; exact h1
    have := factsOK_sound fs _ hpr' h.2
    simpa using this

theorem naOK_sound {prior : List (ℕ × ℕ)}
    (hpr : ∀ uv ∈ prior, ¬ G.f.SameCycle (o.φ uv.1) (o.φ uv.2)) {pu pv px qv : ℕ}
    (h : C.naOK prior pu pv px qv = true) (z : D) (hz : G.f.SameCycle z (o.φ pu))
    (hez : G.f.SameCycle (G.e z) (o.φ pv)) : False := by
  have hp := hG.hp
  have KN := fun {s t : ℕ} (h : C.known prior s t = true) => known_sound hp S o hpr h
  have SF := fun {s t : ℕ} (h : C.sameF s t = true) => sameF_sound hp S o h
  unfold Conf.naOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu, hv⟩, hx⟩, hq⟩, hi⟩, hux⟩, hvq⟩, hxq⟩, k1⟩, k2⟩, k3⟩, k4⟩, k5⟩ := h
  have ex := e_sc (G := G) (o.φ px)
  rw [phi_ni S o hx] at ex
  have eq' := e_sc (G := G) (o.φ qv)
  rw [phi_ni S o hq] at eq'
  rcases tri3 hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc (a := G.e z) (x := o.φ px)
    (b := G.e (o.φ qv)) (by rw [(hp _).1]; exact hz.trans (SF hux))
    (ex.trans ((SF hxq).trans eq'.symm))
    (by rw [(hp _).1]; exact (SF hvq).symm.trans hez.symm)
    (fun h' => KN k1 (hez.symm.trans h')) (fun h' => KN k2 (h'.trans eq'))
    (fun h' => KN k3 (eq'.symm.trans (h'.trans hez)))
    with h' | h'
  · rw [o.hn _ hx] at h'; exact KN k4 (hez.symm.trans h')
  · rw [o.he _ hx hi, o.hn _ (S.eC_lt px hx)] at h'; exact KN k5 (hez.symm.trans h')

end Good

end FCT.Map

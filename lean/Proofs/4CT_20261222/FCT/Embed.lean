module

public import FCT.Ring5
public import FCT.Reduce

@[expose] public section

/-!
# Realisations of configurations are injective

A *realisation* of a configuration `C` in a map `G` is a dart map commuting with `n` everywhere
and with `e` on inner darts, whose kernel faces have the right sizes in `G`. In a minimal
counterexample (`Good`-type hypotheses) a realisation is injective, given finite facts about
`C` (checked by `decide`): a shortest "bad pair" of faces (same image, different faces of `C`)
gives a ring of at most five faces of `G`, which `one_edge`, `tri_node`, `quad_chord` and
`pent_ring` rule out.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function FCT.Dred

universe u

/-- The number of darts on face `P` of `C`. -/
def _root_.FCT.Dred.Conf.flen (C : Conf) (P : ℕ) : ℕ := ((List.range C.m).filter (fun y => C.face y == P)).length

/-- A dart path through kernel faces: `u j` lies on a kernel face and `e (u j)` lies on the face
of `u (j+1)`. -/
def PathOK (C : Conf) (u : ℕ → ℕ) (r : ℕ) : Prop :=
  (∀ j < r, u j < C.m ∧ C.k ≤ C.face (u j)) ∧ ∀ j, j + 1 < r → C.face (C.eC (u j)) = C.face (u (j + 1))

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D}

section Real

variable {C : Conf} (S : C.Spec) (cub : ∀ y < C.m, C.nC (C.nC (C.nC y)) = y)
  (rep : ℕ → ℕ)
  (hrep : ∀ y < C.m, rep (C.face y) < C.m ∧ ∃ i, (C.fC)^[i] (rep (C.face y)) = y ∧
    ∀ j < i, C.inner ((C.fC)^[j] (rep (C.face y))) = true)
  (hlen : ∀ y < C.m, C.k ≤ C.face y → (C.fC)^[C.flen (C.face y)] y = y)
  (φ : ℕ → D) (hφn : ∀ y < C.m, G.n (φ y) = φ (C.nC y))
  (hφe : ∀ y < C.m, C.inner y = true → G.e (φ y) = φ (C.eC y))
  (hper : ∀ y < C.m, C.k ≤ C.face y → minimalPeriod G.f (φ y) = C.flen (C.face y))

include S in
theorem inner_of_k {y : ℕ} (hy : y < C.m) (hk : C.k ≤ C.face y) : C.inner y = true := by
  by_contra hc
  obtain ⟨i, hi, hiw⟩ := S.cut_ring y hy (by simpa using hc)
  have := S.ring_face i hi; rw [hiw] at this; omega

include S in
theorem fC_lt' {y : ℕ} (hy : y < C.m) : C.fC y < C.m := S.ni_lt _ (S.eC_lt y hy)

include S in
theorem inner_eC {y : ℕ} (hy : y < C.m) (h : C.inner y = true) : C.inner (C.eC y) = true := by
  simp only [Conf.inner, bne_iff_ne, ne_eq] at h ⊢
  rw [S.ee y hy]; exact fun e => h e.symm

include S in
/-- Across an inner dart: the face of `n⁻¹ y` is the face across the edge of `y`. -/
theorem face_ni {y : ℕ} (hy : y < C.m) (h : C.inner y = true) : C.face (C.ni y) = C.face (C.eC y) := by
  have h1 : C.fC (C.eC y) = C.ni y := by
    show C.ni (C.eC (C.eC y)) = C.ni y; rw [S.ee y hy]
  rw [← h1, S.face_f _ (S.eC_lt y hy) (inner_eC S hy h)]

include S cub in
theorem ni_eq {y : ℕ} (hy : y < C.m) : C.ni y = C.nC (C.nC y) := by
  have := cub _ (S.ni_lt y hy)
  rw [S.n_ni y hy] at this; exact this.symm

include S in
theorem fC_iter_k {y : ℕ} (hy : y < C.m) (hk : C.k ≤ C.face y) (i : ℕ) :
    (C.fC)^[i] y < C.m ∧ C.face ((C.fC)^[i] y) = C.face y := by
  induction i with
  | zero => exact ⟨hy, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [iterate_succ_apply']
    exact ⟨fC_lt' S h1, by rw [S.face_f _ h1 (inner_of_k S h1 (h2 ▸ hk)), h2]⟩

include S hφn in
theorem phi_ni' {y : ℕ} (hy : y < C.m) : G.n.symm (φ y) = φ (C.ni y) := by
  apply G.n.injective; simp only [Equiv.apply_symm_apply]
  rw [hφn _ (S.ni_lt y hy), S.n_ni y hy]

include S hφn hφe in
theorem phi_f (hp : G.Plain) {y : ℕ} (hy : y < C.m) (h : C.inner y = true) :
    G.f (φ y) = φ (C.fC y) := by
  rw [G.f_eq_n_inv_e hp, hφe y hy h, phi_ni' S φ hφn (S.eC_lt y hy)]; rfl

include S hφn hφe in
theorem phi_f_iter (hp : G.Plain) {y : ℕ} (hy : y < C.m) (i : ℕ)
    (h : ∀ j < i, C.inner ((C.fC)^[j] y) = true) :
    (⇑G.f)^[i] (φ y) = φ ((C.fC)^[i] y) ∧ (C.fC)^[i] y < C.m := by
  induction i with
  | zero => exact ⟨rfl, hy⟩
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => h j (by omega))
    rw [iterate_succ_apply', iterate_succ_apply', h1, phi_f S φ hφn hφe hp h2 (h i (by omega))]
    exact ⟨rfl, fC_lt' S h2⟩

include S hrep hφn hφe in
/-- Darts on one face of `C` map to one face of `G`. -/
theorem sameF (hp : G.Plain) {y y' : ℕ} (hy : y < C.m) (hy' : y' < C.m)
    (h : C.face y = C.face y') : G.f.SameCycle (φ y) (φ y') := by
  obtain ⟨hr, i, hi, hin⟩ := hrep y hy
  obtain ⟨-, i', hi', hin'⟩ := hrep y' hy'
  rw [← h] at hi' hin'
  have e1 := (phi_f_iter S φ hφn hφe hp hr i hin).1
  have e2 := (phi_f_iter S φ hφn hφe hp hr i' hin').1
  rw [hi] at e1; rw [hi'] at e2
  rw [← e1, ← e2]
  exact (sameCycle_iter G.f i _).symm.trans (sameCycle_iter G.f i' _)

include S hrep in
theorem rep_face {y : ℕ} (hy : y < C.m) : C.face (rep (C.face y)) = C.face y := by
  obtain ⟨hr, j, hj, hin⟩ := hrep y hy
  have hf : ∀ t ≤ j, (C.fC)^[t] (rep (C.face y)) < C.m ∧
      C.face ((C.fC)^[t] (rep (C.face y))) = C.face (rep (C.face y)) := by
    intro t ht
    induction t with
    | zero => exact ⟨hr, rfl⟩
    | succ t ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      rw [iterate_succ_apply']
      exact ⟨fC_lt' S a, by rw [S.face_f _ a (hin t (by omega)), b]⟩
  have := (hf j le_rfl).2
  rw [hj] at this
  exact this.symm

include S hrep hlen hφn hφe hper in
/-- Kernel faces map injectively. -/
theorem kinj (hp : G.Plain) {y y' : ℕ} (hy : y < C.m) (hy' : y' < C.m)
    (h : C.face y = C.face y') (hk : C.k ≤ C.face y) (he : φ y = φ y') : y = y' := by
  obtain ⟨hr, i, hi, -⟩ := hrep y hy
  obtain ⟨-, i', hi', -⟩ := hrep y' hy'
  rw [← h] at hi'
  set r := rep (C.face y)
  have hrk : C.face r = C.face y := rep_face S rep hrep hy
  have hkr : C.k ≤ C.face r := hrk ▸ hk
  have inr : ∀ j, C.inner ((C.fC)^[j] r) = true := fun j =>
    inner_of_k S (fC_iter_k S hr hkr j).1 ((fC_iter_k S hr hkr j).2 ▸ hkr)
  have e1 := (phi_f_iter S φ hφn hφe hp hr i (fun j _ => inr j)).1
  have e2 := (phi_f_iter S φ hφn hφe hp hr i' (fun j _ => inr j)).1
  rw [hi] at e1; rw [hi'] at e2
  have hP := hper r hr hkr
  have hpos : 0 < minimalPeriod G.f (φ r) := by
    rw [hP]; exact List.length_pos_of_mem (a := r) (by simp [hr])
  rw [← e1, ← e2, ← iterate_mod_minimalPeriod_eq, ← iterate_mod_minimalPeriod_eq (n := i')] at he
  have hmod := iter_inj G.f (φ r) (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) he
  rw [hP] at hmod
  have hL := hlen r hr hkr
  have hcyc : ∀ t, (C.fC)^[t] r = (C.fC)^[t % C.flen (C.face r)] r := by
    intro t
    conv_lhs => rw [← Nat.mod_add_div t (C.flen (C.face r)), iterate_add_apply]
    congr 1
    induction t / C.flen (C.face r) with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, iterate_add_apply, hL, ih]
  rw [← hi, ← hi', hcyc i, hcyc i', hmod]

include S hφn hφe in
/-- Every dart on the image of a kernel face is the image of a dart of that face. -/
theorem ksurj (hp : G.Plain) {y : ℕ} (hy : y < C.m) (hk : C.k ≤ C.face y) {d : D}
    (h : G.f.SameCycle (φ y) d) : ∃ y' < C.m, C.face y' = C.face y ∧ φ y' = d := by
  obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
  rw [← iter_eq_pow] at hi
  have inr : ∀ j, C.inner ((C.fC)^[j] y) = true := fun j =>
    inner_of_k S (fC_iter_k S hy hk j).1 ((fC_iter_k S hy hk j).2 ▸ hk)
  obtain ⟨e1, hl⟩ := phi_f_iter S φ hφn hφe hp hy i (fun j _ => inr j)
  exact ⟨_, hl, (fC_iter_k S hy hk i).2, by rw [← e1, hi]⟩

end Real

section Paths

variable {C : Conf}

theorem PathOK.sub {u : ℕ → ℕ} {r : ℕ} (h : PathOK C u r) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) :
    PathOK C (fun t => u (i + t)) (j - i) :=
  ⟨fun t ht => h.1 _ (by omega), fun t ht => by
    have := h.2 (i + t) (by omega); dsimp only; rwa [show i + (t + 1) = i + t + 1 by omega]⟩

/-- Remove the loop between two visits `i < j` of one face. -/
theorem PathOK.cut {u : ℕ → ℕ} {r : ℕ} (h : PathOK C u r) {i j : ℕ} (hij : i < j) (hj : j < r)
    (hf : C.face (u i) = C.face (u j)) :
    PathOK C (fun t => if t < i then u t else u (t + (j - i))) (r - (j - i)) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩ <;> dsimp only
  · split_ifs with h1
    · exact h.1 t (by omega)
    · exact h.1 _ (by omega)
  · by_cases h1 : t + 1 < i
    · rw [ite_eq_left (by omega), ite_eq_left h1]; exact h.2 t (by omega)
    · by_cases h2 : t + 1 = i
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), show t + 1 + (j - i) = j by omega, ← hf,
          ← h2]
        exact h.2 t (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), show t + 1 + (j - i) = t + (j - i) + 1 by omega]
        exact h.2 _ (by omega)

/-- Jump from face `u p` to face `u q` (`p < q`) along an edge `v`. -/
theorem PathOK.jump {u : ℕ → ℕ} {r : ℕ} (h : PathOK C u r) {p q v : ℕ} (hpq : p < q) (hq : q < r)
    (hv : v < C.m) (hvf : C.face v = C.face (u p)) (hve : C.face (C.eC v) = C.face (u q)) :
    PathOK C (fun t => if t < p then u t else if t = p then v else u (t - p - 1 + q))
      (p + 1 + (r - q)) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩ <;> dsimp only
  · split_ifs with h1 h2
    · exact h.1 t (by omega)
    · exact ⟨hv, hvf ▸ (h.1 p (by omega)).2⟩
    · exact h.1 _ (by omega)
  · by_cases h1 : t + 1 < p
    · rw [ite_eq_left (by omega), ite_eq_left h1]; exact h.2 t (by omega)
    · by_cases h2 : t + 1 = p
      · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h2, hvf, ← h2]
        exact h.2 t (by omega)
      · by_cases h3 : t = p
        · rw [ite_eq_right (by omega), ite_eq_left h3, ite_eq_right (by omega), ite_eq_right (by omega),
            show t + 1 - p - 1 + q = q by omega, hve]
        · rw [ite_eq_right (by omega), ite_eq_right h3, ite_eq_right (by omega), ite_eq_right (by omega),
            show t + 1 - p - 1 + q = t - p - 1 + q + 1 by omega]
          exact h.2 _ (by omega)

/-- The sub-path from `u p` to `u q`, then one more edge `y` out of the face of `u q`. -/
theorem PathOK.snoc {u : ℕ → ℕ} {r : ℕ} (h : PathOK C u r) {p q y : ℕ} (hpq : p ≤ q) (hq : q < r)
    (hy : y < C.m) (hyf : C.face y = C.face (u q)) :
    PathOK C (fun t => if t < q - p then u (p + t) else y) (q - p + 1) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩ <;> dsimp only
  · split_ifs with h1
    · exact h.1 _ (by omega)
    · exact ⟨hy, hyf ▸ (h.1 q hq).2⟩
  · by_cases h1 : t + 1 < q - p
    · rw [ite_eq_left (by omega), ite_eq_left h1, show p + (t + 1) = p + t + 1 by omega]
      exact h.2 _ (by omega)
    · rw [ite_eq_left (by omega), ite_eq_right h1, hyf, show q = p + t + 1 by omega]
      exact h.2 _ (by omega)

theorem PathOK.two {a b : ℕ} (ha : a < C.m) (hak : C.k ≤ C.face a) (hb : b < C.m)
    (hbk : C.k ≤ C.face b) (hab : C.face (C.eC a) = C.face b) :
    PathOK C (fun t => if t = 0 then a else b) 2 := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩ <;> dsimp only
  · split_ifs
    · exact ⟨ha, hak⟩
    · exact ⟨hb, hbk⟩
  · have : t = 0 := by omega
    subst this; simpa using hab

end Paths

/-- A bad pair along a path of length `r`: the start face and the end face differ in `C` but
have the same image face in `G`. -/
def BadAt (C : Conf) (G : Map D) (φ : ℕ → D) (u : ℕ → ℕ) (r : ℕ) : Prop :=
  PathOK C u r ∧ 0 < r ∧ C.face (u 0) ≠ C.face (C.eC (u (r - 1))) ∧
    G.f.SameCycle (φ (u 0)) (φ (C.eC (u (r - 1))))

end FCT.Map

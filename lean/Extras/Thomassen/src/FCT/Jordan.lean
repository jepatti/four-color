import FCT.Cut
import FCT.StepNF

/-!
# A ring of faces cuts the map (Jordan for face rings)

Faces `F_0, …, F_{k-1}` (pairwise distinct) with edges `x_i` from `F_i` to `F_{i+1}` (indices mod
`k`). Cut the `k` edges one at a time (`stepFE`: each dart becomes its own edge-end). The first
cuts change the face count by at most one each, the last one splits a face (its two sides are on
the merged face), and the Euler inequality then forces a new component: `x_0` and `e x_0` are no
longer connected. The side `K` of `x_0` is `n`-closed, its cut darts are exactly the `x_i`, they
form one hub node of `G.shrink (Outer K)` (in the order `x_0, x_{k-1}, …`), and no face meets two of
them, which is what `cut_le3`/`cut_eq4` need.
Ours; nothing here comes from the Lean port.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function Relation

universe u

variable {D : Type u} [DecidableEq D] [Finite D] (G : Map D) (x : ℕ → D)

/-- Cut the edges `x 0, …, x (i-1)`. -/
def cutF : ℕ → Map D
  | 0 => G
  | i + 1 => (cutF i).stepFE (x i) (G.e (x i))

/-- `w` is a dart of one of the first `i` cut edges. -/
def InX (i : ℕ) (w : D) : Prop := ∃ j < i, w = x j ∨ w = G.e (x j)

variable {G x}

theorem cutF_n (i : ℕ) : (cutF G x i).n = G.n := by
  induction i with
  | zero => rfl
  | succ i ih => simp [cutF, stepFE, ih]

/-! ### Walking along a face -/

theorem seg_rel {R : D → D → Prop} (hR : Equivalence R) {B : D → Prop}
    (hstep : ∀ w, ¬ B w → R w (G.f w)) (s : D) :
    ∀ j, (∀ l < j, ¬ B ((⇑G.f)^[l] s)) → R s ((⇑G.f)^[j] s)
  | 0, _ => hR.refl _
  | j + 1, h => by
    rw [iterate_succ_apply']
    exact hR.trans (seg_rel hR hstep s j (fun l hl => h l (by omega))) (hstep _ (h j (by omega)))

open Classical in
/-- Starting just after `u` on its face, the first marked dart is `v`, when `u, v` are the only
marked darts of the face. -/
theorem firstHit {B : D → Prop} {u v : D} (hu : B u) (hv : B v) (huv : u ≠ v)
    (hs : G.f.SameCycle u v) (hB : ∀ w, B w → G.f.SameCycle u w → w = u ∨ w = v) :
    ∃ j, (⇑G.f)^[j] (G.f u) = v ∧ ∀ l < j, ¬ B ((⇑G.f)^[l] (G.f u)) := by
  obtain ⟨m, hm⟩ := hs.exists_nat_pow_eq
  rw [← iter_eq_pow] at hm
  have hm' : (⇑G.f)^[m + (minimalPeriod G.f u - 1)] (G.f u) = v := by
    rw [← iterate_succ_apply, show (m + (minimalPeriod G.f u - 1)).succ = m + minimalPeriod G.f u by
      have := periodic_pos G.f u; omega, iterate_add_apply, iterate_minimalPeriod, hm]
  have ex : ∃ l, B ((⇑G.f)^[l] (G.f u)) := ⟨_, hm' ▸ hv⟩
  set j := Nat.find ex
  have hj := Nat.find_spec ex
  have hmin : ∀ l < j, ¬ B ((⇑G.f)^[l] (G.f u)) := fun l hl => Nat.find_min ex hl
  have hsc : G.f.SameCycle u ((⇑G.f)^[j] (G.f u)) := by
    rw [← iterate_succ_apply]; exact sameCycle_iter _ _ _
  refine ⟨j, ?_, hmin⟩
  rcases hB _ hj hsc with h | h
  · exfalso
    -- the walk came back to `u` before meeting `v`
    have hper : (⇑G.f)^[j + 1] u = u := by rw [iterate_succ_apply]; exact h
    have hv' : (⇑G.f)^[m % (j + 1)] u = v := by
      have hP : IsPeriodicPt G.f (j + 1) u := hper
      rw [hP.iterate_mod_apply, hm]
    rcases Nat.eq_zero_or_pos (m % (j + 1)) with h0 | h0
    · rw [h0] at hv'; exact huv hv'
    · have hl : m % (j + 1) - 1 < j := by have := Nat.mod_lt m (show j + 1 > 0 by omega); omega
      apply hmin _ hl
      rw [← iterate_succ_apply, show (m % (j + 1) - 1).succ = m % (j + 1) by omega, hv']
      exact hv
  · exact h

section Ring

variable (hp : G.Plain) {k : ℕ}
  (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)

include hp hX in
theorem inX_succ {i : ℕ} (hi : i < k) (w : D) :
    G.InX x (i + 1) w ↔ G.InX x i w ∨ w = x i ∨ w = G.e (x i) := by
  constructor
  · rintro ⟨j, hj, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact Or.inl ⟨j, hj, h⟩
    · exact Or.inr h
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, by omega, h⟩
    · exact ⟨i, by omega, h⟩

include hp hX in
theorem not_inX_self {i : ℕ} (hi : i < k) : ¬ G.InX x i (x i) ∧ ¬ G.InX x i (G.e (x i)) := by
  refine ⟨fun ⟨j, hj, h⟩ => ?_, fun ⟨j, hj, h⟩ => ?_⟩
  · have := hX i j hi (by omega) h; omega
  · rcases h with h | h
    · have := hX j i (by omega) hi (Or.inr h.symm); omega
    · have : x i = x j := by rw [← (hp (x i)).1, h, (hp (x j)).1]
      have := hX i j hi (by omega) (Or.inl this); omega

open Classical in
include hp hX in
theorem cutF_e (i : ℕ) (hi : i ≤ k) (w : D) :
    (cutF G x i).e w = if G.InX x i w then w else G.e w := by
  classical
  induction i generalizing w with
  | zero => simp [cutF, InX]
  | succ i ih =>
    have hik : i < k := by omega
    obtain ⟨n1, n2⟩ := not_inX_self hp hX hik
    show (swap (x i) (G.e (x i)) * (cutF G x i).e) w = _
    rw [Perm.mul_apply, ih (by omega)]
    have hne : x i ≠ G.e (x i) := Ne.symm (hp _).2
    by_cases h1 : G.InX x i w
    · have a1 : w ≠ x i := fun h => n1 (h ▸ h1)
      have a2 : w ≠ G.e (x i) := fun h => n2 (h ▸ h1)
      rw [if_pos h1, swap_apply_of_ne_of_ne a1 a2, if_pos ((inX_succ hp hX hik w).2 (Or.inl h1))]
    · rw [if_neg h1]
      by_cases h2 : w = x i
      · subst h2
        rw [swap_apply_right, if_pos ((inX_succ hp hX hik _).2 (Or.inr (Or.inl rfl)))]
      by_cases h3 : w = G.e (x i)
      · subst h3
        rw [(hp _).1, swap_apply_left, if_pos ((inX_succ hp hX hik _).2 (Or.inr (Or.inr rfl)))]
      · rw [if_neg (fun h => ((inX_succ hp hX hik w).1 h).elim h1 (fun h' => h'.elim h2 h3))]
        apply swap_apply_of_ne_of_ne
        · intro h; apply h3; rw [← h, (hp w).1]
        · intro h; apply h2; rw [← (hp w).1, h, (hp _).1]

open Classical in
include hp hX in
theorem cutF_f (i : ℕ) (hi : i ≤ k) (w : D) :
    (cutF G x i).f w = if G.InX x i w then G.f (G.e w) else G.f w := by
  classical
  induction i generalizing w with
  | zero => simp [cutF, InX]
  | succ i ih =>
    have hik : i < k := by omega
    obtain ⟨n1, n2⟩ := not_inX_self hp hX hik
    show ((cutF G x i).f * swap (x i) (G.e (x i))) w = _
    rw [Perm.mul_apply]
    by_cases h2 : w = x i
    · subst h2
      rw [swap_apply_left, ih (by omega), if_neg n2,
        if_pos ((inX_succ hp hX hik _).2 (Or.inr (Or.inl rfl)))]
    by_cases h3 : w = G.e (x i)
    · subst h3
      rw [swap_apply_right, ih (by omega), if_neg n1, (hp _).1,
        if_pos ((inX_succ hp hX hik _).2 (Or.inr (Or.inr rfl)))]
    rw [swap_apply_of_ne_of_ne h2 h3, ih (by omega)]
    by_cases h1 : G.InX x i w
    · rw [if_pos h1, if_pos ((inX_succ hp hX hik w).2 (Or.inl h1))]
    · rw [if_neg h1, if_neg (fun h => ((inX_succ hp hX hik w).1 h).elim h1 (fun h' => h'.elim h2 h3))]

open Classical in
include hp hX in
theorem cutF_e_x {i : ℕ} (hi : i < k) : (cutF G x i).e (x i) = G.e (x i) := by
  rw [cutF_e hp hX i hi.le, if_neg (not_inX_self hp hX hi).1]

include hp hX in
theorem cutF_orbits_e (i : ℕ) (hi : i ≤ k) : orbits (cutF G x i).e = orbits G.e + i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hik : i < k := by omega
    show orbits (swap (x i) (G.e (x i)) * (cutF G x i).e) = _
    rw [orbits_eq, ncyc_swapL_split _ _ _ (Ne.symm (hp _).2) ⟨1, by simp [cutF_e_x hp hX hik]⟩,
      ← orbits_eq, ih (by omega)]
    ring

include hp in
theorem cutF_orbits_f_step (i : ℕ) :
    orbits (cutF G x i).f ≤ orbits (cutF G x (i + 1)).f + 1 := by
  show orbits (cutF G x i).f ≤ orbits ((cutF G x i).f * swap (x i) (G.e (x i))) + 1
  rw [orbits_eq, orbits_eq]
  by_cases h : (cutF G x i).f.SameCycle (x i) (G.e (x i))
  · have := ncyc_swapR_split (cutF G x i).f (x i) (G.e (x i)) (Ne.symm (hp _).2) h
    unfold swapR at this; omega
  · have := ncyc_swapR_merge (cutF G x i).f (x i) (G.e (x i)) h
    unfold swapR at this; omega

include hp in
theorem cutF_orbits_f (i : ℕ) : orbits G.f ≤ orbits (cutF G x i).f + i := by
  induction i with
  | zero => simp [cutF]
  | succ i ih => have := cutF_orbits_f_step (x := x) hp i; omega

include hp hX in
theorem cutF_comp_step {i : ℕ} (hi : i < k) :
    (cutF G x i).components ≤ (cutF G x (i + 1)).components := by
  have c := step_counts (x i) (G.e (x i)) (cutF G x i).f (cutF G x i).e (cutF G x i).n
    (Relation.EqvGen.rel _ _ (Or.inr (Or.inl (cutF_e_x hp hX hi).symm)))
  show ncomp (cutF G x i).e (cutF G x i).n (cutF G x i).f ≤
    ncomp (swap (x i) (G.e (x i)) * (cutF G x i).e) (cutF G x i).n
      ((cutF G x i).f * swap (x i) (G.e (x i)))
  rw [ncomp_rot (cutF G x i).e, ncomp_rot (cutF G x i).n,
    ncomp_rot (Equiv.swap (x i) (G.e (x i)) * (cutF G x i).e), ncomp_rot (cutF G x i).n]
  exact c.1

include hp hX in
theorem cutF_comp (i : ℕ) (hi : i ≤ k) : G.components ≤ (cutF G x i).components := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (ih (by omega)).trans (cutF_comp_step hp hX (by omega))

include hp hX in
/-- **Cutting a face ring disconnects**: if the last cut splits a face, there are more
components than before. -/
theorem cutF_more_comp (hP : G.Planar) (hk : 0 < k)
    (hlast : (cutF G x (k - 1)).f.SameCycle (x (k - 1)) (G.e (x (k - 1)))) :
    G.components < (cutF G x k).components := by
  have hE := cutF_orbits_e hp hX k le_rfl
  have hN : orbits (cutF G x k).n = orbits G.n := by rw [cutF_n]
  have hF1 := cutF_orbits_f (x := x) hp (k - 1)
  have hF2 : orbits (cutF G x k).f = orbits (cutF G x (k - 1)).f + 1 := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    show orbits ((cutF G x k').f * swap (x k') (G.e (x k'))) = _
    rw [orbits_eq, orbits_eq]
    have := ncyc_swapR_split (cutF G x k').f (x k') (G.e (x k')) (Ne.symm (hp _).2) hlast
    unfold swapR at this; simpa using this
  have hEu := (cutF G x k).euler_le
  unfold Planar at hP
  omega

end Ring

omit [DecidableEq D] in
/-- Converse of `sameCycle_of_agree`: if `σ'` agrees with `σ` on the `σ`-cycle of `a`, the
`σ'`-cycle of `a` stays inside it. -/
theorem sameCycle_of_agree' (σ σ' : Perm D) (a : D) (h : ∀ z, σ.SameCycle a z → σ' z = σ z)
    {w : D} (hw : σ'.SameCycle a w) : σ.SameCycle a w := by
  obtain ⟨m, hm⟩ := hw.exists_nat_pow_eq
  rw [← hm, ← iter_eq_pow,
    iter_agree σ σ' a m (fun i _ => h _ (sameCycle_iter σ i a)) m le_rfl]
  exact sameCycle_iter σ m a

section Faces

variable (hp : G.Plain) {k : ℕ} (hk2 : 2 ≤ k)
  (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
  (hF : ∀ i j, i < k → j < k → G.f.SameCycle (x i) (x j) → i = j)
  (hR : ∀ i, i < k → G.f.SameCycle (G.e (x i)) (x ((i + 1) % k)))

include hR in
theorem ex_face {i : ℕ} (hi : i + 1 < k) : G.f.SameCycle (G.e (x i)) (x (i + 1)) := by
  have := hR i (by omega); rwa [Nat.mod_eq_of_lt hi] at this

include hp hX hF hR in
/-- Untouched faces: on the `G`-face of `x i` with `j < i`, the cut map agrees with `G`. -/
theorem cutF_f_face {j i : ℕ} (hj : j ≤ k) (hji : j < i) (hi : i < k) {w : D}
    (hw : G.f.SameCycle (x i) w) : (cutF G x j).f w = G.f w := by
  classical
  rw [cutF_f hp hX j hj]
  rw [if_neg]
  rintro ⟨l, hl, h | h⟩
  · subst h; have := hF i l hi (by omega) hw; omega
  · subst h
    have h1 := ex_face hR (i := l) (by omega)
    have := hF i (l + 1) hi (by omega) (hw.trans h1); omega

include hp hk2 hX hF hR in
/-- After cutting `x 0, …, x (j-1)` (`1 ≤ j < k`), the faces `F_0, …, F_j` are one face. -/
theorem cutF_merged {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < k) :
    ∀ i ≤ j, ∀ w, G.f.SameCycle (x i) w → (cutF G x j).f.SameCycle (x 0) w := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hjk' : j < k := by omega
    -- the two sides of `x j` are on different faces of `cutF j`
    have hsep : ¬ (cutF G x j).f.SameCycle (x j) (G.e (x j)) := by
      intro h
      have h2 := sameCycle_of_agree' G.f (cutF G x j).f (G.e (x j))
        (fun z hz => cutF_f_face hp hX hF hR (j := j) (i := j + 1) (by omega) (by omega) (by omega)
          ((ex_face hR (i := j) (by omega)).symm.trans hz)) h.symm
      have := hF j (j + 1) (by omega) (by omega) ((ex_face hR (i := j) (by omega)).symm.trans h2).symm
      omega
    have hJ := sameCycle_swapR_iff_join (cutF G x j).f (x j) (G.e (x j)) hsep
    intro i hi w hw
    show (swapR (cutF G x j).f (x j) (G.e (x j))).SameCycle (x 0) w
    rw [hJ]
    -- `x j` is on the face of `x 0` in `cutF j`
    have hx0 : (cutF G x j).f.SameCycle (x 0) (x j) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact Perm.SameCycle.refl _ _
      · exact ih hj0 hjk' j le_rfl _ (Perm.SameCycle.refl _ _)
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · -- an old face
      left
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · have : i = 0 := by omega
        subst this; simp at hi ⊢
        exact sameCycle_of_agree G.f (cutF G x 0).f (x 0) (fun z _ => rfl) hw
      · exact ih hj0 hjk' i (by omega) w hw
    · -- the new face `F_{j+1}`
      right; left
      refine ⟨hx0, ?_⟩
      exact sameCycle_of_agree G.f (cutF G x j).f (G.e (x j))
        (fun z hz => cutF_f_face hp hX hF hR (j := j) (i := j + 1) (by omega) (by omega) hjk
          ((ex_face hR (i := j) (by omega)).symm.trans hz))
        ((ex_face hR (i := j) (by omega)).trans hw)

include hp hk2 hX hF hR in
theorem cutF_hlast : (cutF G x (k - 1)).f.SameCycle (x (k - 1)) (G.e (x (k - 1))) := by
  have hM := cutF_merged hp hk2 hX hF hR (j := k - 1) (by omega) (by omega)
  have a := hM (k - 1) le_rfl _ (Perm.SameCycle.refl _ _)
  have h0 := hR (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, Nat.mod_self] at h0
  have b := hM 0 (by omega) _ h0.symm
  exact a.symm.trans b

include hp hk2 hX hF hR in
theorem ring_disconnects (hP : G.Planar) : G.components < (cutF G x k).components :=
  cutF_more_comp hp hX hP (by omega) (cutF_hlast hp hk2 hX hF hR)

omit [DecidableEq D] in
theorem components_le_of_conn (M M' : Map D) (h : ∀ a b, M.Conn a b → M'.Conn a b) :
    M'.components ≤ M.components := by
  unfold components
  apply Nat.card_le_card_of_surjective
    (Quotient.map (sa := ⟨EqvGen M.Link, EqvGen.is_equivalence _⟩)
      (sb := ⟨EqvGen M'.Link, EqvGen.is_equivalence _⟩) id (fun a b hab => h a b hab))
  intro q
  induction q using Quotient.inductionOn with
  | h a => exact ⟨Quotient.mk _ a, rfl⟩

include hR hF in
/-- The marked darts on the face `F_{i+1}` are `x (i+1)` and `e (x i)`. -/
theorem bad_face {i : ℕ} (hi : i + 1 < k) {w : D} (hw : G.InX x k w)
    (hs : G.f.SameCycle (x (i + 1)) w) : w = x (i + 1) ∨ w = G.e (x i) := by
  obtain ⟨l, hl, h | h⟩ := hw
  · subst h; left; rw [hF (i + 1) l hi hl hs]
  · subst h; right
    have h1 := hR l hl
    rcases Nat.lt_or_eq_of_le (show l + 1 ≤ k by omega) with h2 | h2
    · rw [Nat.mod_eq_of_lt h2] at h1
      have := hF (i + 1) (l + 1) hi h2 (hs.trans h1); rw [show l = i by omega]
    · rw [h2, Nat.mod_self] at h1
      have := hF (i + 1) 0 hi (by omega) (hs.trans h1); omega

/-- In the fully cut map, darts off the cut edges keep their `G`-face successor. -/
theorem cut_step (hp : G.Plain) (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
    (w : D) (hw : ¬ G.InX x k w) : (cutF G x k).Conn w (G.f w) := by
  classical
  have := cutF_f hp hX k le_rfl w; rw [if_neg hw] at this
  rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))

include hp hX hF hR in
theorem conn_x_succ {i : ℕ} (hi : i + 1 < k) : (cutF G x k).Conn (x i) (x (i + 1)) := by
  classical
  have hb : ∀ {l}, l < k → G.InX x k (x l) ∧ G.InX x k (G.e (x l)) :=
    fun {l} hl => ⟨⟨l, hl, Or.inl rfl⟩, ⟨l, hl, Or.inr rfl⟩⟩
  have hne : G.e (x i) ≠ x (i + 1) := fun h => by
    have := hX (i + 1) i hi (by omega) (Or.inr h.symm); omega
  obtain ⟨j, hj, hmin⟩ := firstHit (B := G.InX x k) (hb (by omega : i < k)).2 (hb hi).1 hne
    (ex_face hR hi) (fun w hw hs => (bad_face hF hR hi hw ((ex_face hR hi).symm.trans hs)).symm)
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have h1 := seg_rel hS (cut_step hp hX) _ j hmin
  rw [hj] at h1
  have h0 : (cutF G x k).Conn (x i) (G.f (G.e (x i))) := by
    have := cutF_f hp hX k le_rfl (x i); rw [if_pos (hb (by omega)).1] at this
    rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
  exact hS.trans h0 h1

include hp hX hF hR in
theorem conn_ex_succ {i : ℕ} (hi : i + 1 < k) :
    (cutF G x k).Conn (G.e (x (i + 1))) (G.e (x i)) := by
  classical
  have hb : ∀ {l}, l < k → G.InX x k (x l) ∧ G.InX x k (G.e (x l)) :=
    fun {l} hl => ⟨⟨l, hl, Or.inl rfl⟩, ⟨l, hl, Or.inr rfl⟩⟩
  have hne : x (i + 1) ≠ G.e (x i) := fun h => by
    have := hX (i + 1) i hi (by omega) (Or.inr h); omega
  obtain ⟨j, hj, hmin⟩ := firstHit (B := G.InX x k) (hb hi).1 (hb (by omega : i < k)).2 hne
    (ex_face hR hi).symm (fun w hw hs => bad_face hF hR hi hw hs)
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have h1 := seg_rel hS (cut_step hp hX) _ j hmin
  rw [hj] at h1
  have h0 : (cutF G x k).Conn (G.e (x (i + 1))) (G.f (x (i + 1))) := by
    have := cutF_f hp hX k le_rfl (G.e (x (i + 1)))
    rw [if_pos (hb hi).2, (hp _).1] at this
    rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
  exact hS.trans h0 h1

include hp hX hF hR in
theorem conn_x0 {i : ℕ} (hi : i < k) :
    (cutF G x k).Conn (x 0) (x i) ∧ (cutF G x k).Conn (G.e (x 0)) (G.e (x i)) := by
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  induction i with
  | zero => exact ⟨hS.refl _, hS.refl _⟩
  | succ i ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    exact ⟨hS.trans a (conn_x_succ hp hX hF hR hi),
      hS.trans b (hS.symm (conn_ex_succ hp hX hF hR hi))⟩

include hp hk2 hX hF hR in
/-- **Jordan for face rings**: after cutting the ring edges, the two ends of `x 0` are in
different components. -/
theorem ring_separates (hP : G.Planar) : ¬ (cutF G x k).Conn (x 0) (G.e (x 0)) := by
  classical
  intro hc
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have bad : ∀ w, G.InX x k w → (cutF G x k).Conn (x 0) w := by
    rintro w ⟨l, hl, h | h⟩ <;> subst h
    · exact (conn_x0 hp hX hF hR hl).1
    · exact hS.trans hc (conn_x0 hp hX hF hR hl).2
  have bad_e : ∀ w, G.InX x k w → G.InX x k (G.e w) := by
    rintro w ⟨l, hl, h | h⟩ <;> subst h
    · exact ⟨l, hl, Or.inr rfl⟩
    · exact ⟨l, hl, Or.inl (hp _).1⟩
  have hle := components_le_of_conn G (cutF G x k) (fun a b hab => by
    refine eqvGen_le hS ?_ hab
    rintro a b (h | h | h) <;> subst h
    · by_cases ha : G.InX x k a
      · exact hS.trans (hS.symm (bad a ha)) (bad _ (bad_e a ha))
      · have := cutF_e hp hX k le_rfl a; rw [if_neg ha] at this
        rw [← this]; exact EqvGen.rel _ _ (Or.inl rfl)
    · rw [← cutF_n (x := x) k]; exact EqvGen.rel _ _ (Or.inr (Or.inl rfl))
    · by_cases ha : G.InX x k a
      · have he := bad_e a ha
        have := cutF_f hp hX k le_rfl (G.e a); rw [if_pos he, (hp a).1] at this
        refine hS.trans (hS.trans (hS.symm (bad a ha)) (bad _ he)) ?_
        rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
      · exact cut_step hp hX a ha)
  have := ring_disconnects hp hk2 hX hF hR hP
  omega

end Faces

end FCT.Map

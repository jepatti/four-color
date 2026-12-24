module

public import FranklinWheel.RingAdj
public import FranklinWheel.Faces

@[expose] public section

/-!
# Every Franklin wheel in a minimal counterexample appears cleanly

Birkhoff's short-ring facts (`tri3_wheel`, `quad4_wheel`, `pent5`: three mutually adjacent faces meet at a
node, a ring of four faces has a chord, a ring of five faces has a chord or surrounds one face)
and "two faces share at most one edge" (`one_edge`) show that the hub, the `n` wheel faces and
the `2n - 2` ring faces are different faces, and that two ring faces share an edge only when
they are next to each other in the ring.
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function

universe u

namespace Map

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D} {x : D} {n : ℕ}

theorem adj_symm (hp : G.Plain) {u v : D} (h : G.Adj u v) : G.Adj v u := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨G.e z, h2, by rw [(hp z).1]; exact h1⟩

theorem adj_trans_right {u v v' : D} (h : G.Adj u v) (hv : G.SameFace v v') : G.Adj u v' := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, h1, hv.symm.trans h2⟩

theorem adj_trans_left {u u' v : D} (h : G.Adj u v) (hu : G.SameFace u u') : G.Adj u' v := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, hu.symm.trans h1, h2⟩

theorem adj_irrefl (hb : G.Bridgeless) {u : D} (h : G.Adj u u) : False := by
  obtain ⟨z, h1, h2⟩ := h
  exact hb z (h1.symm.trans h2)

/-- At a node with three darts, every dart of the node sees the same three faces. -/
theorem atNode_move (hc : G.Cubic) {z u F : D} (hF : G.AtNode z F)
    (hu : u = z ∨ u = G.n z ∨ u = G.n⁻¹ z) : G.AtNode u F := by
  have n3 : ∀ y, G.n (G.n y) = G.n⁻¹ y := fun y => by
    rw [Perm.eq_inv_iff_eq]; exact hc y
  have i1 : ∀ y, G.n⁻¹ (G.n y) = y := fun y => by simp
  have i2 : ∀ y, G.n (G.n⁻¹ y) = y := fun y => by simp
  have i3 : ∀ y, G.n⁻¹ (G.n⁻¹ y) = G.n y := fun y => by
    rw [Perm.inv_eq_iff_eq, Perm.inv_eq_iff_eq, hc]
  unfold AtNode at *
  rcases hu with rfl | rfl | rfl
  · exact hF
  · rw [n3, i1]; tauto
  · rw [i2, i3]; tauto

namespace FranklinShape

variable (h : G.FranklinShape x n) (hp : G.Plain) (hP : G.Planar) (hb : G.Bridgeless)
  (hmin : G.MinBelow) (hc : G.Cubic) (hn : G.NoPinch) (hnc : ¬ G.FourColorable)
include h hp hP hb hmin hc hn hnc

/-! ### Adjacencies of the wheel -/

omit hP hb hmin hc hn hnc in
theorem hub_inj {a b : ℕ} (ha : a < n) (hb' : b < n) (hab : (⇑G.f)^[a] x = (⇑G.f)^[b] x) :
    a = b := by
  have hs : minimalPeriod G.f x = n := h.hub_size
  exact iterate_injOn_Iio_minimalPeriod (f := G.f) (x := x) (show a ∈ Set.Iio _ by rw [hs]; exact ha)
    (show b ∈ Set.Iio _ by rw [hs]; exact hb') hab

omit hP hb hmin hc hn hnc in
theorem adj_hw {i : ℕ} (hi : i < n) : G.Adj (G.region x n 0) (G.region x n (1 + i)) := by
  rw [G.region_zero, G.region_w x hi]
  exact ⟨(⇑G.f)^[i] x, G.sameFace_iter x i, Perm.SameCycle.refl _ _⟩

omit hP hb hmin hc hn hnc in
theorem adj_ws {i j : ℕ} (hi : i < n) (hj : j < wsize n i) :
    G.Adj (G.region x n (1 + i)) (G.region x n (sideReg n i j)) := by
  refine ⟨(⇑G.f)^[j] (G.wd x i), by rw [G.region_w x hi]; exact G.sameFace_iter _ j, ?_⟩
  exact (h.side_face hp hi hj).1

omit hP hb hmin hc hn hnc in
theorem adj_hub_inv {F : D} (hF : G.Adj (G.region x n 0) F) :
    ∃ t < n, G.SameFace F (G.region x n (1 + t)) := by
  obtain ⟨z, h1, h2⟩ := hF
  rw [G.region_zero] at h1
  obtain ⟨t, ht, rfl⟩ := h.hub_iter_lt h1
  exact ⟨t, ht, by rw [G.region_w x ht]; exact h2⟩

omit hP hb hmin hc hn hnc in
theorem adj_w_inv {i : ℕ} (hi : i < n) {F : D} (hF : G.Adj (G.region x n (1 + i)) F) :
    ∃ j < wsize n i, G.SameFace F (G.region x n (sideReg n i j)) := by
  obtain ⟨z, h1, h2⟩ := hF
  rw [G.region_w x hi] at h1
  obtain ⟨j, hj, rfl⟩ := h.wd_iter_lt hi h1
  exact ⟨j, hj, h2.trans (h.side_face hp hi hj).1.symm⟩

omit h hp hP hb hmin hc hn hnc in
/-- Ring face `p` lies across side `rJ p` of wheel face `rI p`. -/
theorem ring_reg (h5 : 5 ≤ n) {p : ℕ} (hp' : p < 2 * n - 2) :
    sideReg n (rI n p) (rJ n p) = 1 + n + p := by
  obtain ⟨h1, h2, h3, h4⟩ := rIJ h5 hp'
  rw [sideReg_of_ring (by omega) h3, h4]

/-! ### One edge between two faces -/

/-- Different sides of a wheel face lead to different faces. -/
theorem oeW {i j j' : ℕ} (hi : i < n) (hj : j < wsize n i) (hj' : j' < wsize n i)
    (hs : G.SameFace (G.region x n (sideReg n i j)) (G.region x n (sideReg n i j'))) : j = j' := by
  have e := one_edge hp hP hb hmin hc hn hnc (a := (⇑G.f)^[j] (G.wd x i))
    (c := (⇑G.f)^[j'] (G.wd x i)) ((G.sameFace_iter _ j).symm.trans (G.sameFace_iter _ j'))
    ((h.side_face hp hi hj).1.symm.trans (hs.trans (h.side_face hp hi hj').1))
  exact h.wd_iter_inj hi hj hj' e

/-- Different hub sides lead to different wheel faces. -/
theorem c2 {a b : ℕ} (ha : a < n) (hb' : b < n)
    (hs : G.SameFace (G.region x n (1 + a)) (G.region x n (1 + b))) : a = b := by
  rw [G.region_w x ha, G.region_w x hb'] at hs
  have e := one_edge hp hP hb hmin hc hn hnc (a := (⇑G.f)^[a] x) (c := (⇑G.f)^[b] x)
    ((G.sameFace_iter x a).symm.trans (G.sameFace_iter x b)) hs
  exact h.hub_inj hp ha hb' e

omit hP hmin hc hn hnc in
theorem c1 {i : ℕ} (hi : i < n) : ¬ G.SameFace (G.region x n 0) (G.region x n (1 + i)) := by
  rw [G.region_zero, G.region_w x hi]
  intro hs
  exact hb ((⇑G.f)^[i] x) ((G.sameFace_iter x i).symm.trans hs)

theorem c3 {p : ℕ} (hp' : p < 2 * n - 2) :
    ¬ G.SameFace (G.region x n 0) (G.region x n (1 + n + p)) := by
  have h5 := h.hn5
  obtain ⟨h1, h2, h3, -⟩ := rIJ h5 hp'
  intro hs
  rw [← ring_reg h5 hp', show (0 : ℕ) = sideReg n (rI n p) 0 by unfold sideReg; simp] at hs
  have := h.oeW hp hP hb hmin hc hn hnc h1 (by have := h.wsize_ge (rI n p); omega) (by omega) hs
  omega

/-- Two different wheel faces sharing an edge are next to each other. -/
theorem ww {i k : ℕ} (hi : i < n) (hk : k < n) (hik : i ≠ k)
    (hA : G.Adj (G.region x n (1 + i)) (G.region x n (1 + k))) : k = prv n i ∨ k = nxt n i := by
  have h5 := h.hn5
  set y : ℕ → D := fun j => if j = 0 then G.region x n 0 else if j = 1 then G.region x n (1 + i)
    else G.region x n (1 + k) with hy
  have y0 : y 0 = G.region x n 0 := rfl
  have y1 : y 1 = G.region x n (1 + i) := rfl
  have y2 : y 2 = G.region x n (1 + k) := rfl
  have C1 : ∀ {m}, m < n → ¬ G.SameFace (G.region x n 0) (G.region x n (1 + m)) :=
    fun hm => h.c1 hp hb hm
  have C2 : ∀ {a b}, a < n → b < n → G.SameFace (G.region x n (1 + a)) (G.region x n (1 + b)) →
    a = b := fun ha hb' hs => h.c2 hp hP hb hmin hc hn hnc ha hb' hs
  have hF : ∀ a b, a < 3 → b < 3 → G.SameFace (y a) (y b) → a = b := by
    intro a b ha hb' hs
    interval_cases a <;> interval_cases b <;> simp only [y0, y1, y2] at hs
    all_goals first
      | rfl
      | exact absurd hs (C1 hi)
      | exact absurd hs (C1 hk)
      | exact absurd hs.symm (C1 hi)
      | exact absurd hs.symm (C1 hk)
      | exact absurd (C2 hi hk hs) hik
      | exact absurd (C2 hk hi hs).symm hik
  have hAd : ∀ a, a < 3 → G.Adj (y a) (y ((a + 1) % 3)) := by
    intro a ha
    interval_cases a
    · exact h.adj_hw hp hi
    · exact hA
    · exact adj_symm hp (h.adj_hw hp hk)
  obtain ⟨z, hz⟩ := tri3_wheel hp hP hb hmin hc hn hnc y hF hAd
  -- a hub dart at the node
  obtain ⟨u, hu, hux⟩ : ∃ u, (u = z ∨ u = G.n z ∨ u = G.n⁻¹ z) ∧ G.SameFace x u := by
    have := hz 0 (by omega)
    rw [y0, G.region_zero] at this
    rcases this with h' | h' | h'
    · exact ⟨_, Or.inl rfl, h'⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h'⟩
    · exact ⟨_, Or.inr (Or.inr rfl), h'⟩
  obtain ⟨t, ht, rfl⟩ := h.hub_iter_lt hux
  -- the faces at the hub node `f^t x`
  have nt : G.SameFace (G.region x n (1 + prv n t)) (G.n ((⇑G.f)^[t] x)) := by
    rw [G.region_w x (prv_lt (by omega) ht)]
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · have e : x = G.f ((⇑G.f)^[n - 1] x) := by
        rw [← G.f_iter_succ, show n - 1 + 1 = n by omega, h.hub_iter]
      simp only [Function.iterate_zero, id]
      conv_rhs => rw [e]
      rw [G.n_f hp]
      unfold prv wd; simp
      exact Perm.SameCycle.refl _ _
    · have e : (⇑G.f)^[t] x = G.f ((⇑G.f)^[t - 1] x) := by
        rw [← G.f_iter_succ, show t - 1 + 1 = t by omega]
      rw [e, G.n_f hp]
      unfold prv wd; rw [ite_eq_right (by omega)]
      exact Perm.SameCycle.refl _ _
  have nt' : G.SameFace (G.region x n (1 + t)) (G.n⁻¹ ((⇑G.f)^[t] x)) := by
    rw [G.region_w x ht, G.ninv_eq_f_e]
    exact G.sameFace_f _
  have look : ∀ m, m < n → G.AtNode ((⇑G.f)^[t] x) (G.region x n (1 + m)) →
      m = prv n t ∨ m = t := by
    intro m hm hat
    rcases hat with h' | h' | h'
    · exact absurd ((G.sameFace_iter x t).trans h'.symm) (by rw [← G.region_zero x n]; exact C1 hm)
    · exact Or.inl (C2 hm (prv_lt (by omega) ht) (h'.trans nt.symm))
    · exact Or.inr (C2 hm ht (h'.trans nt'.symm))
  have li := look i hi (atNode_move hc (hz 1 (by omega)) hu)
  have lk := look k hk (atNode_move hc (hz 2 (by omega)) hu)
  have np := nxt_prv (by omega : 0 < n) ht
  have pn := prv_nxt (by omega : 0 < n) hi
  rcases li with rfl | rfl <;> rcases lk with rfl | rfl
  · exact absurd rfl hik
  · exact Or.inr np.symm
  · left; rfl
  · exact absurd rfl hik

omit h hp hP hb hmin hc hn hnc in
theorem sr1 (i : ℕ) : sideReg n i 1 = 1 + prv n i := by unfold sideReg; simp

omit h hp hP hb hmin hc hn hnc in
theorem srl (i : ℕ) : sideReg n i (wsize n i - 1) = 1 + nxt n i := by
  have := wsize_cases (n := n) i
  unfold sideReg; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]

omit h hp hP hb hmin hc hn hnc in
theorem sr0 (i : ℕ) : sideReg n i 0 = 0 := by unfold sideReg; simp

/-- A wheel face is not a ring face. -/
theorem c4 {k p : ℕ} (hk : k < n) (hp' : p < 2 * n - 2) :
    ¬ G.SameFace (G.region x n (1 + k)) (G.region x n (1 + n + p)) := by
  have h5 := h.hn5
  obtain ⟨h1, h2, h3, -⟩ := rIJ h5 hp'
  set i := rI n p
  set j := rJ n p
  have hw := h.wsize_ge i
  intro hs
  rw [← ring_reg h5 hp'] at hs
  by_cases e0 : k = i
  · rw [e0] at hs
    apply hb ((⇑G.f)^[j] (G.wd x i))
    have := (h.w_face h1 j).symm.trans (hs.trans (h.side_face hp h1 (j := j) (by omega)).1)
    exact this
  by_cases e1 : k = prv n i
  · rw [e1, ← sr1] at hs
    have := h.oeW hp hP hb hmin hc hn hnc h1 (by omega) (by omega) hs; omega
  by_cases e2 : k = nxt n i
  · rw [e2, ← srl] at hs
    have := h.oeW hp hP hb hmin hc hn hnc h1 (by omega) (by omega) hs; omega
  have hA := adj_trans_right (h.adj_ws hp h1 (j := j) (by omega)) hs.symm
  rcases h.ww hp hP hb hmin hc hn hnc h1 hk (Ne.symm e0) hA with e | e
  · exact e1 e
  · exact e2 e

omit hP hb hmin hc hn hnc in
/-- The faces at a node of wheel face `i`. -/
theorem wheel_node {i s : ℕ} (hi : i < n) (hs : s < wsize n i) {F : D}
    (hF : G.AtNode ((⇑G.f)^[s] (G.wd x i)) F) :
    G.SameFace F (G.region x n (1 + i)) ∨
    G.SameFace F (G.region x n (sideReg n i (if s = 0 then wsize n i - 1 else s - 1))) ∨
    G.SameFace F (G.region x n (sideReg n i s)) := by
  have hw := h.wsize_ge i
  rcases hF with h' | h' | h'
  · exact Or.inl (h'.trans (h.w_face hi s).symm)
  · right; left
    split_ifs with s0
    · subst s0
      have e := h.n_wd0 hp hi
      simp only [Function.iterate_zero, id] at h'
      rw [e] at h'
      exact h'.trans (h.side_face hp hi (by omega)).1.symm
    · rw [h.n_iter_wd hp (by omega)] at h'
      exact h'.trans (h.side_face hp hi (by omega)).1.symm
  · right; right
    rw [G.ninv_wd hp] at h'
    exact h'.trans ((G.sameFace_f _).symm.trans (h.side_face hp hi hs).1.symm)

omit hP hb hmin hc hn hnc in
/-- A dart of wheel face `i` at a node that meets wheel face `i`. -/
theorem wheel_dart {i : ℕ} (hi : i < n) {z : D} (hz : G.AtNode z (G.region x n (1 + i))) :
    ∃ s < wsize n i, ((⇑G.f)^[s] (G.wd x i) = z ∨ (⇑G.f)^[s] (G.wd x i) = G.n z ∨
      (⇑G.f)^[s] (G.wd x i) = G.n⁻¹ z) := by
  rw [G.region_w x hi] at hz
  rcases hz with h' | h' | h'
  · obtain ⟨s, hs, e⟩ := h.wd_iter_lt hi h'; exact ⟨s, hs, Or.inl e⟩
  · obtain ⟨s, hs, e⟩ := h.wd_iter_lt hi h'; exact ⟨s, hs, Or.inr (Or.inl e)⟩
  · obtain ⟨s, hs, e⟩ := h.wd_iter_lt hi h'; exact ⟨s, hs, Or.inr (Or.inr e)⟩

/-- Different ring positions give different faces. -/
theorem c5 {p q : ℕ} (hp' : p < 2 * n - 2) (hq : q < 2 * n - 2)
    (hs : G.SameFace (G.region x n (1 + n + p)) (G.region x n (1 + n + q))) : p = q := by
  have h5 := h.hn5
  obtain ⟨i1, j1, j2, pe⟩ := rIJ h5 hp'
  obtain ⟨k1, l1, l2, qe⟩ := rIJ h5 hq
  set i := rI n p
  set j := rJ n p
  set k := rI n q
  set l := rJ n q
  have hwi := h.wsize_ge i
  have hwk := h.wsize_ge k
  have C1 : ∀ {m}, m < n → ¬ G.SameFace (G.region x n 0) (G.region x n (1 + m)) :=
    fun hm => h.c1 hp hb hm
  have C2 : ∀ {a b}, a < n → b < n → G.SameFace (G.region x n (1 + a)) (G.region x n (1 + b)) →
    a = b := fun ha hb' hs => h.c2 hp hP hb hmin hc hn hnc ha hb' hs
  have C3 : ∀ {r}, r < 2 * n - 2 → ¬ G.SameFace (G.region x n 0) (G.region x n (1 + n + r)) :=
    fun hr => h.c3 hp hP hb hmin hc hn hnc hr
  have C4 : ∀ {m r}, m < n → r < 2 * n - 2 →
    ¬ G.SameFace (G.region x n (1 + m)) (G.region x n (1 + n + r)) :=
    fun hm hr => h.c4 hp hP hb hmin hc hn hnc hm hr
  have Fp : G.region x n (sideReg n i j) = G.region x n (1 + n + p) := by rw [ring_reg h5 hp']
  have Fq : G.region x n (sideReg n k l) = G.region x n (1 + n + q) := by rw [ring_reg h5 hq]
  by_cases eik : i = k
  · have := h.oeW hp hP hb hmin hc hn hnc i1 (j := j) (j' := l) (by omega) (by rw [eik]; omega)
      (by rw [Fp, eik, Fq]; exact hs)
    rw [← pe, ← qe]; simp only [i, j, k, l] at eik this ⊢; rw [eik, this]
  -- consecutive wheel faces: the shared face would be the corner between them
  have consec : ∀ {a b c d r t : ℕ}, a < n → c < n → c = nxt n a → 3 ≤ b → b + 2 ≤ wsize n a →
      3 ≤ d → d + 2 ≤ wsize n c → r < 2 * n - 2 → t < 2 * n - 2 →
      sideReg n a b = 1 + n + r → sideReg n c d = 1 + n + t →
      G.SameFace (G.region x n (1 + n + r)) (G.region x n (1 + n + t)) → False := by
    intro a b c d r t ha hc' hca hb3 hb2 hd3 hd2 hr ht er et hrt
    have hwa := h.wsize_ge a
    have hwc := h.wsize_ge c
    have hac : a ≠ c := by
      intro e; rw [hca] at e; unfold nxt at e; split_ifs at e <;> omega
    set y : ℕ → D := fun m => if m = 0 then G.region x n (1 + a) else if m = 1 then
      G.region x n (1 + c) else G.region x n (1 + n + r) with hy
    have y0 : y 0 = G.region x n (1 + a) := rfl
    have y1 : y 1 = G.region x n (1 + c) := rfl
    have y2 : y 2 = G.region x n (1 + n + r) := rfl
    have hF : ∀ u v, u < 3 → v < 3 → G.SameFace (y u) (y v) → u = v := by
      intro u v hu hv hs
      interval_cases u <;> interval_cases v <;> simp only [y0, y1, y2] at hs
      all_goals first
        | rfl
        | exact absurd (C2 ha hc' hs) hac
        | exact absurd (C2 hc' ha hs).symm hac
        | exact absurd hs (C4 ha hr)
        | exact absurd hs (C4 hc' hr)
        | exact absurd hs.symm (C4 ha hr)
        | exact absurd hs.symm (C4 hc' hr)
    have Ac : G.Adj (G.region x n (1 + a)) (G.region x n (1 + c)) := by
      have := h.adj_ws hp ha (j := wsize n a - 1) (by omega)
      rwa [srl, ← hca] at this
    have Ar : G.Adj (G.region x n (1 + a)) (G.region x n (1 + n + r)) := by
      have := h.adj_ws hp ha (j := b) (by omega); rwa [er] at this
    have At : G.Adj (G.region x n (1 + c)) (G.region x n (1 + n + r)) := by
      have := h.adj_ws hp hc' (j := d) (by omega); rw [et] at this
      exact adj_trans_right this hrt.symm
    have hAd : ∀ u, u < 3 → G.Adj (y u) (y ((u + 1) % 3)) := by
      intro u hu
      interval_cases u
      · exact Ac
      · exact At
      · exact adj_symm hp Ar
    obtain ⟨z, hz⟩ := tri3_wheel hp hP hb hmin hc hn hnc y hF hAd
    obtain ⟨s, hs, hu⟩ := h.wheel_dart hp ha (hz 0 (by omega))
    have nc := h.wheel_node hp ha hs (atNode_move hc (hz 1 (by omega)) hu)
    have nr := h.wheel_node hp ha hs (atNode_move hc (hz 2 (by omega)) hu)
    simp only [y1, y2] at nc nr
    -- which side of `a` is wheel face `c`, which is the ring face
    have sc : ∀ {v}, v < wsize n a → G.SameFace (G.region x n (1 + c))
        (G.region x n (sideReg n a v)) → v = wsize n a - 1 := by
      intro v hv hsv
      rw [hca, ← srl] at hsv
      exact (h.oeW hp hP hb hmin hc hn hnc ha (by omega) hv hsv).symm
    have sr : ∀ {v}, v < wsize n a → G.SameFace (G.region x n (1 + n + r))
        (G.region x n (sideReg n a v)) → v = b := by
      intro v hv hsv
      rw [← er] at hsv
      exact (h.oeW hp hP hb hmin hc hn hnc ha (by omega) hv hsv).symm
    have nc' : ¬ G.SameFace (G.region x n (1 + c)) (G.region x n (1 + a)) :=
      fun e => hac (C2 hc' ha e).symm
    have nr' : ¬ G.SameFace (G.region x n (1 + n + r)) (G.region x n (1 + a)) :=
      fun e => C4 ha hr e.symm
    have hps : (if s = 0 then wsize n a - 1 else s - 1) < wsize n a := by split_ifs <;> omega
    rcases nc with e | e | e
    · exact nc' e
    · have v1 := sc hps e
      rcases nr with e' | e' | e'
      · exact nr' e'
      · have := sr hps e'; omega
      · have := sr hs e'; split_ifs at v1 <;> omega
    · have v1 := sc hs e
      rcases nr with e' | e' | e'
      · exact nr' e'
      · -- the ring face is the corner `b = wsize a - 2`; it is also side 2 of `c`
        have v2 := sr hps e'
        split_ifs at v2 with s0
        · omega
        have hb' : b = wsize n a - 2 := by omega
        have pa : prv n c = a := by rw [hca]; exact prv_nxt (by omega) ha
        have e2 : sideReg n c 2 = 1 + n + r := by
          rw [sideReg_of_ring le_rfl (by omega), pos_two (by have := h.hn5; omega) hc', pa,
            ← hb', ← sideReg_of_ring (k := a) (by omega) hb2, er]
          all_goals omega
        have := h.oeW hp hP hb hmin hc hn hnc hc' (j := 2) (j' := d) (by omega) (by omega)
          (by rw [e2, et]; exact hrt)
        omega
      · have := sr hs e'; omega
  by_cases e1 : k = nxt n i
  · exact absurd (consec i1 k1 e1 j1 j2 l1 l2 hp' hq (ring_reg h5 hp') (ring_reg h5 hq) hs) id
  by_cases e2 : i = nxt n k
  · exact absurd (consec k1 i1 e2 l1 l2 j1 j2 hq hp' (ring_reg h5 hq) (ring_reg h5 hp') hs.symm) id
  -- otherwise a chordless ring of four faces
  exfalso
  set y : ℕ → D := fun m => if m = 0 then G.region x n 0 else if m = 1 then G.region x n (1 + i)
    else if m = 2 then G.region x n (1 + n + p) else G.region x n (1 + k) with hy
  have y0 : y 0 = G.region x n 0 := rfl
  have y1 : y 1 = G.region x n (1 + i) := rfl
  have y2 : y 2 = G.region x n (1 + n + p) := rfl
  have y3 : y 3 = G.region x n (1 + k) := rfl
  have hF : ∀ u v, u < 4 → v < 4 → G.SameFace (y u) (y v) → u = v := by
    intro u v hu hv hs'
    interval_cases u <;> interval_cases v <;> simp only [y0, y1, y2, y3] at hs'
    all_goals first
      | rfl
      | exact absurd hs' (C1 i1)
      | exact absurd hs' (C1 k1)
      | exact absurd hs'.symm (C1 i1)
      | exact absurd hs'.symm (C1 k1)
      | exact absurd hs' (C3 hp')
      | exact absurd hs'.symm (C3 hp')
      | exact absurd hs' (C4 i1 hp')
      | exact absurd hs' (C4 k1 hp')
      | exact absurd hs'.symm (C4 i1 hp')
      | exact absurd hs'.symm (C4 k1 hp')
      | exact absurd (C2 i1 k1 hs') eik
      | exact absurd (C2 k1 i1 hs').symm eik
  have hAd : ∀ u, u < 4 → G.Adj (y u) (y ((u + 1) % 4)) := by
    intro u hu
    interval_cases u
    · exact h.adj_hw hp i1
    · have := h.adj_ws hp i1 (j := j) (by omega); rwa [ring_reg h5 hp'] at this
    · have := h.adj_ws hp k1 (j := l) (by omega); rw [ring_reg h5 hq] at this
      exact adj_symm hp (adj_trans_right this hs.symm)
    · exact adj_symm hp (h.adj_hw hp k1)
  rcases quad4_wheel hp hP hb hmin hc hn hnc y hF hAd with hA | hA
  · simp only [y0, y2] at hA
    obtain ⟨t, ht, e⟩ := h.adj_hub_inv hp hA
    exact C4 ht hp' e.symm
  · simp only [y1, y3] at hA
    rcases h.ww hp hP hb hmin hc hn hnc i1 k1 eik hA with e | e
    · apply e2; rw [e]; exact (nxt_prv (by omega) i1).symm
    · exact e1 e

/-- A ring face next to wheel face `m` lies across one of its ring sides. -/
theorem ring_side {m r : ℕ} (hm : m < n) (hr : r < 2 * n - 2)
    (hA : G.Adj (G.region x n (1 + m)) (G.region x n (1 + n + r))) :
    ∃ a, 2 ≤ a ∧ a + 2 ≤ wsize n m ∧ pos n m a = r := by
  have h5 := h.hn5
  obtain ⟨a, ha, hs⟩ := h.adj_w_inv hp hm hA
  rcases sideReg_cases (n := n) (k := m) ha with ⟨-, e⟩ | e | e | ⟨a2, a3, e⟩
  · rw [e] at hs; exact absurd hs.symm (h.c3 hp hP hb hmin hc hn hnc hr)
  · rw [e] at hs; exact absurd hs.symm (h.c4 hp hP hb hmin hc hn hnc (prv_lt (by omega) hm) hr)
  · rw [e] at hs; exact absurd hs.symm (h.c4 hp hP hb hmin hc hn hnc (nxt_lt (by omega) hm) hr)
  · rw [e] at hs
    exact ⟨a, a2, a3, (h.c5 hp hP hb hmin hc hn hnc hr (pos_lt h5 hm a2 a3) hs).symm⟩

/-- Two adjacent ring faces next to one wheel face are next to each other in the ring. -/
theorem cn {m p q : ℕ} (hm : m < n) (hp' : p < 2 * n - 2) (hq : q < 2 * n - 2) (hpq : p ≠ q)
    (hAp : G.Adj (G.region x n (1 + m)) (G.region x n (1 + n + p)))
    (hAq : G.Adj (G.region x n (1 + m)) (G.region x n (1 + n + q)))
    (hpq' : G.Adj (G.region x n (1 + n + p)) (G.region x n (1 + n + q))) :
    q = rnx n p ∨ p = rnx n q := by
  have h5 := h.hn5
  have hw := h.wsize_ge m
  obtain ⟨a, a2, a3, rfl⟩ := h.ring_side hp hP hb hmin hc hn hnc hm hp' hAp
  obtain ⟨b, b2, b3, rfl⟩ := h.ring_side hp hP hb hmin hc hn hnc hm hq hAq
  have C4 : ∀ {r}, r < 2 * n - 2 →
    ¬ G.SameFace (G.region x n (1 + m)) (G.region x n (1 + n + r)) :=
    fun hr => h.c4 hp hP hb hmin hc hn hnc hm hr
  set y : ℕ → D := fun u => if u = 0 then G.region x n (1 + m) else if u = 1 then
    G.region x n (1 + n + pos n m a) else G.region x n (1 + n + pos n m b) with hy
  have y0 : y 0 = G.region x n (1 + m) := rfl
  have y1 : y 1 = G.region x n (1 + n + pos n m a) := rfl
  have y2 : y 2 = G.region x n (1 + n + pos n m b) := rfl
  have hF : ∀ u v, u < 3 → v < 3 → G.SameFace (y u) (y v) → u = v := by
    intro u v hu hv hs
    interval_cases u <;> interval_cases v <;> simp only [y0, y1, y2] at hs
    all_goals first
      | rfl
      | exact absurd hs (C4 hp')
      | exact absurd hs (C4 hq)
      | exact absurd hs.symm (C4 hp')
      | exact absurd hs.symm (C4 hq)
      | exact absurd (h.c5 hp hP hb hmin hc hn hnc hp' hq hs) hpq
      | exact absurd (h.c5 hp hP hb hmin hc hn hnc hq hp' hs).symm hpq
  have hAd : ∀ u, u < 3 → G.Adj (y u) (y ((u + 1) % 3)) := by
    intro u hu
    interval_cases u
    · exact hAp
    · exact hpq'
    · exact adj_symm hp hAq
  obtain ⟨z, hz⟩ := tri3_wheel hp hP hb hmin hc hn hnc y hF hAd
  obtain ⟨s, hs, hu⟩ := h.wheel_dart hp hm (hz 0 (by omega))
  have na := h.wheel_node hp hm hs (atNode_move hc (hz 1 (by omega)) hu)
  have nb := h.wheel_node hp hm hs (atNode_move hc (hz 2 (by omega)) hu)
  simp only [y1, y2] at na nb
  have sv : ∀ {c v}, 2 ≤ c → c + 2 ≤ wsize n m → v < wsize n m →
      G.SameFace (G.region x n (1 + n + pos n m c)) (G.region x n (sideReg n m v)) → v = c := by
    intro c v c2 c3 hv hsv
    rw [← sideReg_of_ring c2 c3] at hsv
    exact (h.oeW hp hP hb hmin hc hn hnc hm (by omega) hv hsv).symm
  have hps : (if s = 0 then wsize n m - 1 else s - 1) < wsize n m := by split_ifs <;> omega
  have hab : a ≠ b := fun e => hpq (by rw [e])
  rcases na with e | e | e
  · exact absurd e.symm (C4 hp')
  · have va := sv a2 a3 hps e
    rcases nb with e' | e' | e'
    · exact absurd e'.symm (C4 hq)
    · have vb := sv b2 b3 hps e'; omega
    · have vb := sv b2 b3 hs e'
      split_ifs at va with s0
      · omega
      · left
        rw [← vb, show s = (s - 1) + 1 by omega, pos_succ h5 hm (j := s - 1) (by omega) (by omega),
          ← va]
  · have va := sv a2 a3 hs e
    rcases nb with e' | e' | e'
    · exact absurd e'.symm (C4 hq)
    · have vb := sv b2 b3 hps e'
      split_ifs at vb with s0
      · omega
      · right
        rw [← va, show s = (s - 1) + 1 by omega, pos_succ h5 hm (j := s - 1) (by omega) (by omega),
          ← vb]
    · have vb := sv b2 b3 hs e'; omega

set_option maxHeartbeats 1000000 in
/-- **Ring faces sharing an edge are next to each other in the ring.** -/
theorem ring_ind {p q : ℕ} (hp' : p < 2 * n - 2) (hq : q < 2 * n - 2)
    (hA : G.Adj (G.region x n (1 + n + p)) (G.region x n (1 + n + q))) :
    q = rnx n p ∨ p = rnx n q := by
  have h5 := h.hn5
  have hpq : p ≠ q := by
    rintro rfl; exact adj_irrefl hb hA
  obtain ⟨i1, j1, j2, pe⟩ := rIJ h5 hp'
  obtain ⟨k1, l1, l2, qe⟩ := rIJ h5 hq
  set i := rI n p
  set k := rI n q
  have Ap : G.Adj (G.region x n (1 + i)) (G.region x n (1 + n + p)) := by
    have := h.adj_ws hp i1 (j := rJ n p) (by omega); rwa [ring_reg h5 hp'] at this
  have Aq : G.Adj (G.region x n (1 + k)) (G.region x n (1 + n + q)) := by
    have := h.adj_ws hp k1 (j := rJ n q) (by omega); rwa [ring_reg h5 hq] at this
  have CN := fun {m} (hm : m < n) => h.cn hp hP hb hmin hc hn hnc hm hp' hq hpq
  have C1 : ∀ {m}, m < n → ¬ G.SameFace (G.region x n 0) (G.region x n (1 + m)) :=
    fun hm => h.c1 hp hb hm
  have C2 : ∀ {a b}, a < n → b < n → G.SameFace (G.region x n (1 + a)) (G.region x n (1 + b)) →
    a = b := fun ha hb' hs => h.c2 hp hP hb hmin hc hn hnc ha hb' hs
  have C3 : ∀ {r}, r < 2 * n - 2 → ¬ G.SameFace (G.region x n 0) (G.region x n (1 + n + r)) :=
    fun hr => h.c3 hp hP hb hmin hc hn hnc hr
  have C4 : ∀ {m r}, m < n → r < 2 * n - 2 →
    ¬ G.SameFace (G.region x n (1 + m)) (G.region x n (1 + n + r)) :=
    fun hm hr => h.c4 hp hP hb hmin hc hn hnc hm hr
  have C5 : G.SameFace (G.region x n (1 + n + p)) (G.region x n (1 + n + q)) → False :=
    fun e => hpq (h.c5 hp hP hb hmin hc hn hnc hp' hq e)
  by_cases eik : i = k
  · rw [← eik] at Aq; exact CN i1 Ap Aq hA
  by_cases cons : k = nxt n i ∨ k = prv n i
  · -- a ring of four faces: wheel `i`, ring `p`, ring `q`, wheel `k`
    have Aki : G.Adj (G.region x n (1 + k)) (G.region x n (1 + i)) := by
      rcases cons with e | e
      · have := h.adj_ws hp k1 (j := 1) (by have := h.wsize_ge k; omega)
        rw [sr1, e, prv_nxt (by omega) i1] at this; rwa [e]
      · have := h.adj_ws hp k1 (j := wsize n k - 1) (by have := h.wsize_ge k; omega)
        rw [srl, e, nxt_prv (by omega) i1] at this; rwa [e]
    set y : ℕ → D := fun u => if u = 0 then G.region x n (1 + i) else if u = 1 then
      G.region x n (1 + n + p) else if u = 2 then G.region x n (1 + n + q)
      else G.region x n (1 + k) with hy
    have y0 : y 0 = G.region x n (1 + i) := rfl
    have y1 : y 1 = G.region x n (1 + n + p) := rfl
    have y2 : y 2 = G.region x n (1 + n + q) := rfl
    have y3 : y 3 = G.region x n (1 + k) := rfl
    have hF : ∀ u v, u < 4 → v < 4 → G.SameFace (y u) (y v) → u = v := by
      intro u v hu hv hs
      interval_cases u <;> interval_cases v <;> simp only [y0, y1, y2, y3] at hs
      all_goals first
        | rfl
        | exact absurd hs (C4 i1 hp') | exact absurd hs (C4 i1 hq)
        | exact absurd hs (C4 k1 hp') | exact absurd hs (C4 k1 hq)
        | exact absurd hs.symm (C4 i1 hp') | exact absurd hs.symm (C4 i1 hq)
        | exact absurd hs.symm (C4 k1 hp') | exact absurd hs.symm (C4 k1 hq)
        | exact absurd hs C5 | exact absurd hs.symm C5
        | exact absurd (C2 i1 k1 hs) eik | exact absurd (C2 k1 i1 hs).symm eik
    have hAd : ∀ u, u < 4 → G.Adj (y u) (y ((u + 1) % 4)) := by
      intro u hu
      interval_cases u
      · exact Ap
      · exact hA
      · exact adj_symm hp Aq
      · exact Aki
    rcases quad4_wheel hp hP hb hmin hc hn hnc y hF hAd with hc' | hc'
    · simp only [y0, y2] at hc'
      exact CN i1 Ap hc' hA
    · simp only [y1, y3] at hc'
      exact CN k1 (adj_symm hp hc') Aq hA
  · -- a ring of five faces: hub, wheel `i`, ring `p`, ring `q`, wheel `k`
    set y : ℕ → D := fun u => if u = 0 then G.region x n 0 else if u = 1 then
      G.region x n (1 + i) else if u = 2 then G.region x n (1 + n + p) else if u = 3 then
      G.region x n (1 + n + q) else G.region x n (1 + k) with hy
    have y0 : y 0 = G.region x n 0 := rfl
    have y1 : y 1 = G.region x n (1 + i) := rfl
    have y2 : y 2 = G.region x n (1 + n + p) := rfl
    have y3 : y 3 = G.region x n (1 + n + q) := rfl
    have y4 : y 4 = G.region x n (1 + k) := rfl
    have hF : ∀ u v, u < 5 → v < 5 → G.SameFace (y u) (y v) → u = v := by
      intro u v hu hv hs
      interval_cases u <;> interval_cases v <;> simp only [y0, y1, y2, y3, y4] at hs
      all_goals first
        | rfl
        | exact absurd hs (C1 i1) | exact absurd hs (C1 k1)
        | exact absurd hs.symm (C1 i1) | exact absurd hs.symm (C1 k1)
        | exact absurd hs (C3 hp') | exact absurd hs (C3 hq)
        | exact absurd hs.symm (C3 hp') | exact absurd hs.symm (C3 hq)
        | exact absurd hs (C4 i1 hp') | exact absurd hs (C4 i1 hq)
        | exact absurd hs (C4 k1 hp') | exact absurd hs (C4 k1 hq)
        | exact absurd hs.symm (C4 i1 hp') | exact absurd hs.symm (C4 i1 hq)
        | exact absurd hs.symm (C4 k1 hp') | exact absurd hs.symm (C4 k1 hq)
        | exact absurd hs C5 | exact absurd hs.symm C5
        | exact absurd (C2 i1 k1 hs) eik | exact absurd (C2 k1 i1 hs).symm eik
    have hAd : ∀ u, u < 5 → G.Adj (y u) (y ((u + 1) % 5)) := by
      intro u hu
      interval_cases u
      · exact h.adj_hw hp i1
      · exact Ap
      · exact hA
      · exact adj_symm hp Aq
      · exact adj_symm hp (h.adj_hw hp k1)
    have hubring : ∀ {r}, r < 2 * n - 2 →
        ¬ G.Adj (G.region x n 0) (G.region x n (1 + n + r)) := by
      intro r hr hA'
      obtain ⟨t, ht, e⟩ := h.adj_hub_inv hp hA'
      exact C4 ht hr e.symm
    rcases pent5 hp hP hb hmin hc hn hnc y hF hAd with
      (hc' | hc' | hc' | hc' | hc') | ⟨w, hw⟩
    · simp only [y0, y2] at hc'; exact absurd hc' (hubring hp')
    · simp only [y0, y3] at hc'; exact absurd hc' (hubring hq)
    · simp only [y1, y3] at hc'; exact CN i1 Ap hc' hA
    · simp only [y1, y4] at hc'
      rcases h.ww hp hP hb hmin hc hn hnc i1 k1 eik hc' with e | e
      · exact absurd (Or.inr e) cons
      · exact absurd (Or.inl e) cons
    · simp only [y2, y4] at hc'; exact CN k1 (adj_symm hp hc') Aq hA
    · -- one face next to all five: a wheel face, next to both ring faces
      have w0 := (hw 0 (by omega)).2
      have w2 := (hw 2 (by omega)).2
      have w3 := (hw 3 (by omega)).2
      simp only [y0, y2, y3] at w0 w2 w3
      obtain ⟨t, ht, e⟩ := h.adj_hub_inv hp (adj_symm hp w0)
      exact CN ht (adj_trans_left w2 e) (adj_trans_left w3 e) hA

/-- **The clean appearance.** -/
theorem toAt : G.FranklinAt x n := by
  have h5 := h.hn5
  refine ⟨h, ?_, ?_⟩
  · intro k hk l hl hs
    have C1 : ∀ {m}, m < n → ¬ G.SameFace (G.region x n 0) (G.region x n (1 + m)) :=
      fun hm => h.c1 hp hb hm
    have cls : ∀ k, k < 3 * n - 1 → k = 0 ∨ (∃ i, i < n ∧ k = 1 + i) ∨
        (∃ p, p < 2 * n - 2 ∧ k = 1 + n + p) := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · exact Or.inl rfl
      · by_cases hkn : k ≤ n
        · exact Or.inr (Or.inl ⟨k - 1, by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨k - 1 - n, by omega, by omega⟩)
    rcases cls k hk with rfl | ⟨i, hi, rfl⟩ | ⟨p, hp', rfl⟩ <;>
      rcases cls l hl with rfl | ⟨j, hj, rfl⟩ | ⟨q, hq, rfl⟩
    · rfl
    · exact absurd hs (C1 hj)
    · exact absurd hs (h.c3 hp hP hb hmin hc hn hnc hq)
    · exact absurd hs.symm (C1 hi)
    · rw [h.c2 hp hP hb hmin hc hn hnc hi hj hs]
    · exact absurd hs (h.c4 hp hP hb hmin hc hn hnc hi hq)
    · exact absurd hs.symm (h.c3 hp hP hb hmin hc hn hnc hp')
    · exact absurd hs.symm (h.c4 hp hP hb hmin hc hn hnc hj hp')
    · rw [h.c5 hp hP hb hmin hc hn hnc hp' hq hs]
  · intro p hp' q hq hA
    rw [← G.region_r x n p, ← G.region_r x n q] at hA
    rw [rnx_eq_mod h5 hp', rnx_eq_mod h5 hq]
    exact h.ring_ind hp hP hb hmin hc hn hnc hp' hq hA

end FranklinShape

end Map

end FCT

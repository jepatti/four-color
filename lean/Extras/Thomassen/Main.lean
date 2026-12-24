import Thomassen.Defs
import Mathlib.Tactic.IntervalCases

/-!
# Thomassen on planar maps: the induction

`bridge`: every labelled rooted map in the class lands in Thomassen's class `Dec`.
Steps: split off other components (`split_step`), base (two faces), and the steps at the root
node (`root_step`).
-/

namespace FCT.Thom

open Equiv Function FCT FCT.Map Zoo.Thomassen

variable {V0 : Type} [DecidableEq V0] {Adj0 : V0 → V0 → Prop}

section General
variable {E : Type} [Fintype E] [DecidableEq E]

theorem faceLab_eq {H : Map E} {φ : E → V0} (hF : FaceLab H φ) {x y : E} (h : H.f.SameCycle x y) :
    φ x = φ y := by
  obtain ⟨i, rfl⟩ := h
  induction i using Int.induction_on with
  | zero => simp
  | succ i ih => rw [add_comm, zpow_add, zpow_one, Perm.mul_apply, hF.const]; exact ih
  | pred i ih =>
    rw [ih, sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
    have := hF.const (H.f⁻¹ ((H.f ^ (-(i : ℤ))) x))
    simpa using this

theorem pow_mod3 (σ : Perm E) {z : E} (hc : σ (σ (σ z)) = z) (m : ℕ) :
    (σ ^ m) z = (σ ^ (m % 3)) z := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : m < 3
    · rw [Nat.mod_eq_of_lt hm]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
      rw [pow_add, Perm.mul_apply, show (σ ^ 3) z = z by simpa [pow_succ] using hc, ih k (by omega)]
      congr 2; omega

/-- The darts of a node of size three. -/
theorem node3 (σ : Perm E) {z u : E} (hc : σ (σ (σ z)) = z) (h : σ.SameCycle z u) :
    u = z ∨ u = σ z ∨ u = σ (σ z) := by
  obtain ⟨m, -, rfl⟩ := h.exists_nat_pow_eq
  rw [pow_mod3 σ hc]
  have : m % 3 < 3 := Nat.mod_lt _ (by omega)
  interval_cases (m % 3) <;> simp [pow_succ]

/-- A face through two consecutive darts of a node would make a bridge. -/
theorem not_face_n {H : Map E} (hb : H.Bridgeless) (u : E) : ¬ H.f.SameCycle u (H.n u) := by
  intro h
  apply hb (H.n u)
  have h1 : H.f (H.e (H.n u)) = u := by rw [Map.f_e_eq]; simp
  have h2 : H.f.SameCycle (H.e (H.n u)) u := ⟨1, by simpa using h1⟩
  exact h.symm.trans h2.symm

/-- A cubic node of a plain bridgeless map meets each face once. -/
theorem cubic_unpinched {H : Map E} (hb : H.Bridgeless) {z : E}
    (hc : H.n (H.n (H.n z)) = z) {u v : E} (hu : H.n.SameCycle z u) (hv : H.n.SameCycle z v)
    (huv : H.f.SameCycle u v) : u = v := by
  have hc' : ∀ w, H.n.SameCycle z w → H.n (H.n (H.n w)) = w := by
    intro w hw
    rcases node3 H.n hc hw with rfl | rfl | rfl
    · exact hc
    · rw [hc]
    · rw [hc]
  rcases node3 H.n (hc' u hu) (hu.symm.trans hv) with h | h | h
  · exact h.symm
  · exact absurd (h ▸ huv) (not_face_n hb u)
  · have : u = H.n v := by rw [h, hc' u hu]
    exact absurd (this ▸ huv.symm) (not_face_n hb v)

end General

section Restrict
variable {E : Type} [Fintype E] [DecidableEq E]

theorem conn_e (H : Map E) (x : E) : H.Conn x (H.e x) := Relation.EqvGen.rel _ _ (Or.inl rfl)
theorem conn_n (H : Map E) (x : E) : H.Conn x (H.n x) := Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))
theorem conn_f (H : Map E) (x : E) : H.Conn x (H.f x) := Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))

theorem conn_trans {H : Map E} {x y z : E} (h1 : H.Conn x y) (h2 : H.Conn y z) : H.Conn x z :=
  Relation.EqvGen.trans _ _ _ h1 h2
theorem conn_symm {H : Map E} {x y : E} (h : H.Conn x y) : H.Conn y x :=
  Relation.EqvGen.symm _ _ h

theorem connInv (H : Map E) (ρ : E) : H.Invariant (fun z => H.Conn ρ z) :=
  ⟨fun x => ⟨fun h => conn_trans h (conn_symm (conn_e H x)), fun h => conn_trans h (conn_e H x)⟩,
   fun x => ⟨fun h => conn_trans h (conn_symm (conn_n H x)), fun h => conn_trans h (conn_n H x)⟩,
   fun x => ⟨fun h => conn_trans h (conn_symm (conn_f H x)), fun h => conn_trans h (conn_f H x)⟩⟩

variable {H : Map E} {P : E → Prop} [DecidablePred P] (hI : H.Invariant P)

theorem sc_restrict_f {x y : {z // P z}} : (H.restrict hI).f.SameCycle x y ↔ H.f.SameCycle x.1 y.1 :=
  Perm.sameCycle_subtypePerm (h := hI.f)
theorem sc_restrict_n {x y : {z // P z}} : (H.restrict hI).n.SameCycle x y ↔ H.n.SameCycle x.1 y.1 :=
  Perm.sameCycle_subtypePerm (h := hI.n)

include hI in
theorem inv_sc_f {x z : E} (hx : P x) (h1 : H.f.SameCycle x z) : P z := by
  obtain ⟨i, rfl⟩ := h1
  induction i using Int.induction_on with
  | zero => simpa using hx
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]; exact (hI.f _).2 ih
  | pred i ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply]
    refine (hI.f _).1 ?_; simpa using ih

theorem faceLab_restrict {φ : E → V0} (hF : FaceLab H φ) :
    FaceLab (H.restrict hI) (fun z => φ z.1) :=
  ⟨fun z => hF.const z.1, fun _ _ h => (sc_restrict_f hI).2 (hF.inj _ _ h)⟩

theorem adjc_restrict {x y : {z // P z}} : Adjc (H.restrict hI) x y ↔ Adjc H x.1 y.1 := by
  constructor
  · rintro ⟨z, h1, h2⟩
    exact ⟨z.1, (sc_restrict_f hI).1 h1, (sc_restrict_f hI).1 h2⟩
  · rintro ⟨z, h1, h2⟩
    have hz : P z := inv_sc_f hI x.2 h1
    exact ⟨⟨z, hz⟩, (sc_restrict_f hI).2 h1, (sc_restrict_f hI).2 h2⟩

theorem adjOK_restrict {φ : E → V0} (hA : AdjOK Adj0 H φ) :
    AdjOK Adj0 (H.restrict hI) (fun z => φ z.1) :=
  fun x y => (hA x.1 y.1).trans (adjc_restrict hI).symm

theorem classN_restrict {ρ : E} (hN : ClassN H ρ) (hρ : P ρ) :
    ClassN (H.restrict hI) ⟨ρ, hρ⟩ :=
  ⟨plain_restrict hN.plain hI, (restrict_planar hI hN.planar).1,
    restrict_bridgeless hI hN.bridgeless,
    fun z hz => Subtype.ext (hN.cubic z.1 (fun h => hz ((sc_restrict_n hI).2 h))),
    fun z z' hz hz' hzz => Subtype.ext (hN.unpinched z.1 z'.1 ((sc_restrict_n hI).1 hz)
      ((sc_restrict_n hI).1 hz') ((sc_restrict_f hI).1 hzz))⟩

/-- A part with no dart at the node of `ρ` is cubic, so in the class with any root. -/
theorem classN_restrict_far {ρ : E} (hN : ClassN H ρ) (hfar : ∀ z, P z → ¬ H.n.SameCycle ρ z)
    (y : {z // P z}) : ClassN (H.restrict hI) y := by
  have hc : ∀ z : {z // P z}, (H.restrict hI).n ((H.restrict hI).n ((H.restrict hI).n z)) = z :=
    fun z => Subtype.ext (hN.cubic z.1 (hfar z.1 z.2))
  refine ⟨plain_restrict hN.plain hI, (restrict_planar hI hN.planar).1,
    restrict_bridgeless hI hN.bridgeless, fun z _ => hc z, fun z z' hz hz' hzz => ?_⟩
  exact cubic_unpinched (restrict_bridgeless hI hN.bridgeless) (hc y) hz hz' hzz

end Restrict

section Split
variable {E : Type} [Fintype E] [DecidableEq E]

/-- Other components: split them off. -/
theorem split_step {N : ℕ} (ih : IHyp Adj0 N) {H : Map E} {ρ : E} {φ : E → V0}
    (hcard : Fintype.card E ≤ N) (hN : ClassN H ρ) (hF : FaceLab H φ) (hA : AdjOK Adj0 H φ)
    {y : E} (hy : ¬ H.Conn ρ y) : Goal Adj0 H ρ φ := by
  classical
  set P : E → Prop := fun z => H.Conn ρ z with hPdef
  have hInv : H.Invariant P := connInv H ρ
  have hρ : P ρ := Relation.EqvGen.refl _
  have hInvc : H.Invariant (fun z => ¬ P z) := hInv.compl
  have c1 : Fintype.card {z // P z} < N := lt_of_lt_of_le (Fintype.card_subtype_lt hy) hcard
  have c2 : Fintype.card {z // ¬ P z} < N :=
    lt_of_lt_of_le (Fintype.card_subtype_lt (fun h => h hρ)) hcard
  have hfar : ∀ z, ¬ P z → ¬ H.n.SameCycle ρ z := fun z hz h => hz (conn_of_sameCycle_n H h)
  have D1 := ih (H.restrict hInv) ⟨ρ, hρ⟩ (fun z => φ z.1) c1 (classN_restrict hInv hN hρ)
    (faceLab_restrict hInv hF) (adjOK_restrict hInv hA)
  have D2 := ih (H.restrict hInvc) ⟨y, hy⟩ (fun z => φ z.1) c2
    (classN_restrict_far hInvc hN hfar _) (faceLab_restrict hInvc hF) (adjOK_restrict hInvc hA)
  unfold Goal at D1 D2 ⊢
  have hout : outer (H.restrict hInv) ⟨ρ, hρ⟩ (fun z => φ z.1) = outer H ρ φ := by
    unfold outer; congr 1; ext v
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.1, (sc_restrict_n hInv).1 hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, conn_of_sameCycle_n H hz⟩, (sc_restrict_n hInv).2 hz, rfl⟩
  rw [hout] at D1
  have himg : Finset.univ.image φ = Finset.univ.image (fun z : {z // P z} => φ z.1) ∪
      Finset.univ.image (fun z : {z // ¬ P z} => φ z.1) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨z, rfl⟩
      by_cases hz : P z
      · exact Or.inl ⟨⟨z, hz⟩, rfl⟩
      · exact Or.inr ⟨⟨z, hz⟩, rfl⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩) <;> exact ⟨_, rfl⟩
  have hsep : ∀ (x : {z // P z}) (w : {z // ¬ P z}), ¬ H.Conn x.1 w.1 :=
    fun x w h => w.2 (conn_trans x.2 h)
  have hlab : ∀ (x : {z // P z}) (w : {z // ¬ P z}), φ x.1 ≠ φ w.1 :=
    fun x w h => hsep x w (conn_of_sameCycle_f H (hF.inj _ _ h))
  rw [himg]
  refine Dec.disj _ _ _ _ _ _ _ _ D1 D2 ?_ ?_ ?_
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro v ⟨x, rfl⟩ ⟨w, hw⟩; exact hlab x w hw.symm
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro u ⟨x, rfl⟩ v ⟨w, rfl⟩ hadj
    obtain ⟨z, h1, h2⟩ := (hA x.1 w.1).1 hadj
    exact hsep x w (conn_trans (conn_of_sameCycle_f H h1)
      (conn_trans (conn_e H z) (conn_symm (conn_of_sameCycle_f H h2))))
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro v ⟨w, rfl⟩ hv
    simp only [List.mem_cons] at hv
    rcases hv with h | h | h
    · exact hlab ⟨ρ, hρ⟩ w h.symm
    · exact hlab ⟨H.e ρ, conn_e H ρ⟩ w h.symm
    · obtain ⟨z, hz, hzw⟩ := mem_outer.mp h
      exact hlab ⟨z, conn_of_sameCycle_n H hz⟩ w hzw

end Split

end FCT.Thom

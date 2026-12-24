module

public import RP.DelForest
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The pillow: a W × H grid of square faces on a sphere

Two copies (sheets) of a `W × H` rectangle of unit squares ("pixels"), glued along their
boundary. Darts are `(sheet, x, y, side)`, one per side of each pixel. `f` turns round the pixel
(counterclockwise on the front sheet, clockwise on the back), `e` crosses the side into the
neighboring pixel, or onto the other sheet at the boundary, and `n` is forced by
`n ∘ f ∘ e = id`. Faces are pixels; nodes are grid points (interior points once per sheet,
boundary points shared).

`pillow_planar`: the pillow is planar. Only lower bounds on the orbit counts are needed, by
Euler's inequality (`FCT.Map.euler_le`): faces ≥ 2WH (the pixel of a dart), nodes ≥ 2WH + 2
(the grid point of a dart), edges = 4WH (`e` is a fixed-point-free involution), one component.
-/

namespace RP

open Equiv Function FCT FCT.Map

/-! ### Counting orbits from below -/

theorem card_le_orbits {α β : Type*} [Finite α] (p : Perm α) (φ : α → β)
    (hφ : ∀ x, φ (p x) = φ x) (hs : Surjective φ) : Nat.card β ≤ orbits p := by
  have hR : ∀ {x y}, p.SameCycle x y → φ x = φ y := fun h =>
    sameCycle_rec p (R := fun u w => φ u = φ w) ⟨fun _ => rfl, fun h => h.symm,
      fun h1 h2 => h1.trans h2⟩ (fun z => (hφ z).symm) h
  let ψ : Quotient (Perm.SameCycle.setoid p) → β := Quotient.lift φ (fun _ _ h => hR h)
  have hψ : Surjective ψ := fun b => by
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨Quotient.mk _ a, rfl⟩
  have : Finite (Quotient (Perm.SameCycle.setoid p)) := Quotient.finite _
  exact Nat.card_le_card_of_surjective ψ hψ

/-- A fixed-point-free involution has half as many orbits as points. -/
theorem two_mul_orbits_inv {α : Type*} [Finite α] (p : Perm α) (h1 : ∀ x, p (p x) = x)
    (h2 : ∀ x, p x ≠ x) : 2 * orbits p = Nat.card α := by
  classical
  have hp2 : p * p = 1 := Perm.ext fun x => by simp [h1]
  have sc : ∀ x y, p.SameCycle x y ↔ (y = x ∨ y = p x) := by
    intro x y
    constructor
    · rintro ⟨i, rfl⟩
      rcases Int.even_or_odd' i with ⟨m, rfl | rfl⟩
      · left
        rw [zpow_mul, show p ^ (2 : ℤ) = 1 by rw [zpow_two, hp2], one_zpow]; rfl
      · right
        rw [zpow_add, zpow_mul, show p ^ (2 : ℤ) = 1 by rw [zpow_two, hp2], one_zpow, one_mul,
          zpow_one]
    · rintro (rfl | rfl)
      · exact Perm.SameCycle.refl _ _
      · exact ⟨1, by simp⟩
  let Q := Quotient (Perm.SameCycle.setoid p)
  let F : α → Q × Bool := fun x => (Quotient.mk _ x, decide (x = (Quotient.mk _ x : Q).out))
  have hout : ∀ x, ((Quotient.mk _ x : Q).out = x ∨ (Quotient.mk _ x : Q).out = p x) := by
    intro x
    have e0 : (Quotient.mk _ x : Q) = Quotient.mk _ ((Quotient.mk _ x : Q).out) :=
      (Quotient.out_eq _).symm
    have : p.SameCycle x (Quotient.mk (Perm.SameCycle.setoid p) x).out := Quotient.exact e0
    exact (sc _ _).1 this
  have hF : Bijective F := by
    constructor
    · intro x y hxy
      simp only [F, Prod.mk.injEq] at hxy
      obtain ⟨hq, hb⟩ := hxy
      have hxy' : p.SameCycle x y := Quotient.exact hq
      rw [hq] at hb
      rcases (sc _ _).1 hxy' with rfl | rfl
      · rfl
      · exfalso
        set o := (Quotient.mk (Perm.SameCycle.setoid p) (p x) : Q).out
        by_cases hx : x = o
        · have : p x = o := by simpa [hx] using hb
          exact h2 x (this.trans hx.symm)
        · have hpx : p x ≠ o := by simpa [hx] using hb
          have := hout (p x)
          rw [h1] at this
          rcases this with h | h
          · exact hpx h.symm
          · exact hx h.symm
    · rintro ⟨q, b⟩
      induction q using Quotient.inductionOn with
      | h a =>
        set o := (Quotient.mk (Perm.SameCycle.setoid p) a : Q).out with ho
        have hoa : (Quotient.mk (Perm.SameCycle.setoid p) o : Q) = Quotient.mk _ a := by
          rw [ho, Quotient.out_eq]
        have hpo : (Quotient.mk (Perm.SameCycle.setoid p) (p o) : Q) = Quotient.mk _ a := by
          rw [← hoa]; exact Quotient.sound ((sc _ _).2 (Or.inr rfl)).symm
        cases b
        · refine ⟨p o, ?_⟩
          simp only [F, Prod.mk.injEq, hpo, true_and, decide_eq_false_iff_not]
          rw [← ho]; exact h2 o
        · refine ⟨o, ?_⟩
          simp only [F, Prod.mk.injEq, hoa, true_and, decide_eq_true_eq]
          exact ho
  have := Nat.card_congr (Equiv.ofBijective F hF)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at this
  rw [this]; unfold orbits; ring

/-! ### The pillow map -/

variable (W H : ℕ)

/-- Darts: sheet (`false` = front), pixel `(x, y)`, side (0 bottom, 1 right, 2 top, 3 left). -/
abbrev Dart := Bool × Fin W × Fin H × Fin 4

variable {W H}

/-- Cross a side: into the neighboring pixel, or onto the other sheet at the boundary. -/
def pe : Dart W H → Dart W H
  | (s, x, y, k) =>
    if k = 0 then (if h : 0 < y.val then (s, x, ⟨y.val - 1, by omega⟩, 2) else (!s, x, y, 0))
    else if k = 1 then (if h : x.val + 1 < W then (s, ⟨x.val + 1, h⟩, y, 3) else (!s, x, y, 1))
    else if k = 2 then (if h : y.val + 1 < H then (s, x, ⟨y.val + 1, h⟩, 0) else (!s, x, y, 2))
    else (if h : 0 < x.val then (s, ⟨x.val - 1, by omega⟩, y, 1) else (!s, x, y, 3))

theorem pe_pe (d : Dart W H) : pe (pe d) = d := by
  obtain ⟨s, x, y, k⟩ := d
  fin_cases k
  · by_cases h : 0 < y.val
    · have h' : y.val - 1 + 1 < H := by omega
      simp [pe, h, h']; ext; simp; omega
    · simp [pe, h]
  · by_cases h : x.val + 1 < W
    · simp [pe, h]
    · simp [pe, h]
  · by_cases h : y.val + 1 < H
    · simp [pe, h]
    · simp [pe, h]
  · by_cases h : 0 < x.val
    · have h' : x.val - 1 + 1 < W := by omega
      simp [pe, h, h']; ext; simp; omega
    · simp [pe, h]

/-- Turn round the pixel: counterclockwise on the front, clockwise on the back. -/
def pf : Perm (Dart W H) where
  toFun d := (d.1, d.2.1, d.2.2.1, if d.1 then d.2.2.2 - 1 else d.2.2.2 + 1)
  invFun d := (d.1, d.2.1, d.2.2.1, if d.1 then d.2.2.2 + 1 else d.2.2.2 - 1)
  left_inv d := by obtain ⟨s, x, y, k⟩ := d; cases s <;> simp
  right_inv d := by obtain ⟨s, x, y, k⟩ := d; cases s <;> simp

theorem pf_apply (s : Bool) (x : Fin W) (y : Fin H) (k : Fin 4) :
    pf (s, x, y, k) = (s, x, y, if s then k - 1 else k + 1) := rfl

/-- `e` as a permutation. -/
def peP : Perm (Dart W H) := Function.Involutive.toPerm pe pe_pe

theorem peP_apply (d : Dart W H) : peP d = pe d := rfl

/-- **The pillow map.** -/
def pillow (W H : ℕ) : Map (Dart W H) := ⟨peP, (pf * peP)⁻¹, pf, fun x => by simp⟩

theorem pillow_e (d : Dart W H) : (pillow W H).e d = pe d := rfl
theorem pillow_f (d : Dart W H) : (pillow W H).f d = pf d := rfl

theorem pillow_plain : (pillow W H).Plain := by
  intro d
  refine ⟨pe_pe d, fun h => ?_⟩
  obtain ⟨s, x, y, k⟩ := d
  rw [pillow_e] at h
  fin_cases k <;> simp only [pe] at h <;> split_ifs at h <;> simp_all

/-! ### Grid points -/

/-- The start corner of side `k` of pixel `(x, y)`, counterclockwise. -/
def start (x y : ℕ) (k : Fin 4) : ℕ × ℕ :=
  if k = 0 then (x, y) else if k = 1 then (x + 1, y) else if k = 2 then (x + 1, y + 1)
  else (x, y + 1)

/-- The grid point (node) of a dart; boundary points are shared by the two sheets. -/
def corner (d : Dart W H) : Bool × ℕ × ℕ :=
  let c := start d.2.1.val d.2.2.1.val (if d.1 then d.2.2.2 + 1 else d.2.2.2)
  (if c.1 = 0 ∨ c.1 = W ∨ c.2 = 0 ∨ c.2 = H then false else d.1, c.1, c.2)

theorem corner_fe (d : Dart W H) : corner (pf (pe d)) = corner d := by
  obtain ⟨s, x, y, k⟩ := d
  have hx := x.2; have hy := y.2
  fin_cases k
  · by_cases h : 0 < y.val
    · have e1 : y.val - 1 + 1 = y.val := by omega
      cases s <;> simp [pe, pf, h, corner, start, e1]
    · cases s <;> simp [pe, pf, h, corner, start] <;> omega
  · by_cases h : x.val + 1 < W
    · cases s <;> simp [pe, pf, h, corner, start] <;> omega
    · cases s <;> simp [pe, pf, h, corner, start] <;> omega
  · by_cases h : y.val + 1 < H
    · cases s <;> simp [pe, pf, h, corner, start] <;> omega
    · cases s <;> simp [pe, pf, h, corner, start] <;> omega
  · by_cases h : 0 < x.val
    · have e1 : x.val - 1 + 1 = x.val := by omega
      cases s <;> simp [pe, pf, h, corner, start, e1]
    · cases s <;> simp [pe, pf, h, corner, start] <;> omega

theorem corner_n (d : Dart W H) : corner ((pillow W H).n d) = corner d := by
  have : pf (pe ((pillow W H).n d)) = d := by
    show (pf * peP : Perm (Dart W H)) ((pf * peP : Perm (Dart W H))⁻¹ d) = d
    simp
  conv_rhs => rw [← this]
  exact (corner_fe _).symm

/-! ### Orbit counts -/

theorem card_dart : Nat.card (Dart W H) = 8 * W * H := by
  simp [Nat.card_eq_fintype_card]; ring

theorem pillow_orbits_e : orbits (pillow W H).e = 4 * W * H := by
  have := two_mul_orbits_inv (pillow W H).e (fun d => pe_pe d) (fun d => (pillow_plain d).2)
  rw [card_dart] at this; linarith

theorem pillow_orbits_f : 2 * W * H ≤ orbits (pillow W H).f := by
  have := card_le_orbits (pillow W H).f (fun d : Dart W H => (d.1, d.2.1, d.2.2.1))
    (fun d => rfl) (fun p => ⟨(p.1, p.2.1, p.2.2, 0), rfl⟩)
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] at this
  linarith

/-- The pixel that owns a grid point (front: lower left corner; back: upper right corner);
the two grid points `(W, 0)` and `(0, H)` are owned by nobody. -/
def own (c : Bool × ℕ × ℕ) : (Bool × Fin W × Fin H) ⊕ Bool :=
  if h : c.1 = false ∧ c.2.1 < W ∧ c.2.2 < H then .inl (false, ⟨c.2.1, h.2.1⟩, ⟨c.2.2, h.2.2⟩)
  else if h' : 1 ≤ c.2.1 ∧ 1 ≤ c.2.2 ∧ c.2.1 ≤ W ∧ c.2.2 ≤ H then
    .inl (true, ⟨c.2.1 - 1, by omega⟩, ⟨c.2.2 - 1, by omega⟩)
  else .inr (decide (c.2.1 = 0))

theorem pillow_orbits_n (hW : 0 < W) (hH : 0 < H) : 2 * W * H + 2 ≤ orbits (pillow W H).n := by
  have hs : Surjective (fun d : Dart W H => own (W := W) (H := H) (corner d)) := by
    rintro (⟨s, x, y⟩ | b)
    · have hx := x.2; have hy := y.2
      cases s
      · refine ⟨(false, x, y, 0), ?_⟩
        simp [corner, start, own, hx, hy]
      · refine ⟨(true, x, y, 1), ?_⟩
        by_cases hb : x.val + 1 = W ∨ y.val + 1 = H
        · simp [corner, start, own, hb]
          omega
        · have h1 : x.val + 1 ≠ W := by omega
          have h2 : y.val + 1 ≠ H := by omega
          simp [corner, start, own, h1, h2]
    · cases b
      · refine ⟨(false, ⟨W - 1, by omega⟩, ⟨0, hH⟩, 1), ?_⟩
        have e1 : W - 1 + 1 = W := by omega
        simp [corner, start, own, e1]; omega
      · refine ⟨(false, ⟨0, hW⟩, ⟨H - 1, by omega⟩, 3), ?_⟩
        have e1 : H - 1 + 1 = H := by omega
        simp [corner, start, own, e1]
  have := card_le_orbits (pillow W H).n _ (fun d => by simp only [corner_n]) hs
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin] at this
  linarith

/-! ### One component -/

theorem conn_f (d : Dart W H) : (pillow W H).Conn d (pf d) :=
  Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))

theorem conn_e (d : Dart W H) : (pillow W H).Conn d (pe d) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem conn_iter (m : ℕ) (d : Dart W H) : (pillow W H).Conn d ((⇑pf)^[m] d) := by
  induction m generalizing d with
  | zero => exact Relation.EqvGen.refl _
  | succ m ih => rw [iterate_succ_apply]; exact Relation.EqvGen.trans _ _ _ (conn_f d) (ih _)

theorem conn_side0 (s : Bool) (x : Fin W) (y : Fin H) (k : Fin 4) :
    (pillow W H).Conn (s, x, y, k) (s, x, y, 0) := by
  fin_cases k <;> cases s
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.refl _
  · simpa [pf_apply] using conn_iter 3 (false, x, y, 1)
  · simpa [pf_apply] using conn_iter 1 (true, x, y, 1)
  · simpa [pf_apply] using conn_iter 2 (false, x, y, 2)
  · simpa [pf_apply] using conn_iter 2 (true, x, y, 2)
  · simpa [pf_apply] using conn_iter 1 (false, x, y, 3)
  · simpa [pf_apply] using conn_iter 3 (true, x, y, 3)

theorem conn_sides (s : Bool) (x : Fin W) (y : Fin H) (k j : Fin 4) :
    (pillow W H).Conn (s, x, y, k) (s, x, y, j) :=
  Relation.EqvGen.trans _ _ _ (conn_side0 s x y k) (Relation.EqvGen.symm _ _ (conn_side0 s x y j))

theorem conn_right (s : Bool) (n : ℕ) (y : Fin H) (h : n + 1 < W) :
    (pillow W H).Conn (s, ⟨n, by omega⟩, y, 0) (s, ⟨n + 1, h⟩, y, 0) := by
  refine Relation.EqvGen.trans _ _ _ (conn_sides s _ y 0 1) (Relation.EqvGen.trans _ _ _ ?_
    (conn_side0 s _ y 3))
  have := conn_e (W := W) (H := H) (s, ⟨n, by omega⟩, y, 1)
  simp [pe, h] at this; exact this

theorem conn_up (s : Bool) (x : Fin W) (n : ℕ) (h : n + 1 < H) :
    (pillow W H).Conn (s, x, ⟨n, by omega⟩, 0) (s, x, ⟨n + 1, h⟩, 0) := by
  refine Relation.EqvGen.trans _ _ _ (conn_sides s x _ 0 2) ?_
  have := conn_e (W := W) (H := H) (s, x, ⟨n, by omega⟩, 2)
  simp [pe, h] at this; exact this

theorem conn_base (hW : 0 < W) (hH : 0 < H) (d : Dart W H) :
    (pillow W H).Conn d (false, ⟨0, hW⟩, ⟨0, hH⟩, 0) := by
  obtain ⟨s, x, y, k⟩ := d
  have hx : ∀ n (h : n < W), (pillow W H).Conn (s, ⟨n, h⟩, y, 0) (s, ⟨0, hW⟩, y, 0) := by
    intro n
    induction n with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ n ih =>
      intro h
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (conn_right s n y h)) (ih (by omega))
  have hy : ∀ n (h : n < H), (pillow W H).Conn (s, ⟨0, hW⟩, ⟨n, h⟩, 0) (s, ⟨0, hW⟩, ⟨0, hH⟩, 0) := by
    intro n
    induction n with
    | zero => intro _; exact Relation.EqvGen.refl _
    | succ n ih =>
      intro h
      exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (conn_up s _ n h)) (ih (by omega))
  have hs : (pillow W H).Conn (s, ⟨0, hW⟩, ⟨0, hH⟩, 0) (false, ⟨0, hW⟩, ⟨0, hH⟩, 0) := by
    cases s
    · exact Relation.EqvGen.refl _
    · have := conn_e (W := W) (H := H) (true, ⟨0, hW⟩, ⟨0, hH⟩, 0)
      simpa [pe] using this
  exact Relation.EqvGen.trans _ _ _ (conn_side0 s x y k) (Relation.EqvGen.trans _ _ _
    (hx x.val x.2) (Relation.EqvGen.trans _ _ _ (hy y.val y.2) hs))

theorem pillow_components (hW : 0 < W) (hH : 0 < H) : (pillow W H).components ≤ 1 := by
  unfold components
  apply Finite.card_le_one_iff_subsingleton.2
  constructor
  intro a b
  induction a using Quotient.inductionOn
  induction b using Quotient.inductionOn
  apply Quotient.sound
  exact Relation.EqvGen.trans _ _ _ (conn_base hW hH _) (Relation.EqvGen.symm _ _ (conn_base hW hH _))

/-- **The pillow is planar.** -/
theorem pillow_planar (hW : 0 < W) (hH : 0 < H) : (pillow W H).Planar := by
  have h1 := (pillow W H).euler_le
  have h2 := pillow_orbits_e (W := W) (H := H)
  have h3 := pillow_orbits_n hW hH
  have h4 := pillow_orbits_f (W := W) (H := H)
  have h5 := pillow_components hW hH
  have h6 := card_dart (W := W) (H := H)
  unfold Planar
  rw [h6] at h1 ⊢
  have e1 : 4 * W * H = 4 * (W * H) := by ring
  have e2 : 2 * W * H = 2 * (W * H) := by ring
  have e3 : 8 * W * H = 8 * (W * H) := by ring
  rw [e1] at h2; rw [e2] at h3 h4; rw [e3] at h1 ⊢
  omega

end RP

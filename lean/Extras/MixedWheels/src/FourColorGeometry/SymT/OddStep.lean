import FourColorGeometry.SymT.OddAuto
import FourColorGeometry.SymT.SparseT
import FourColorGeometry.SymT.A9Ring

/-!
# The odd-hub game: one class step, and the rounds

A class certificate (`ClsCert i`, one per class, generated) is the tagged Kempe step of class `i` with its
kernel-checked labels. `cls_step`: a ring coloring of class `i` (a coloring with an accepting run of
`cstepL i`) answers every chromogram of its trace with a matching trace that extends to the wheel (`GoodU`) or
is, after a color permutation, the trace of a coloring of a landing class of `i`. `kc_rounds` closes the game:
landing classes have smaller rounds.
-/

namespace FourColor
namespace SymT
namespace Odd

open _root_.List Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse

/-- tags of the frame `(corner private)^m a`: the odd positions before the last -/
def tgO (R p : ℕ) : Bool := decide (p % 2 = 1 ∧ p + 1 < R)

/-- a generated class step with its labels -/
structure ClsCert (i : ℕ) where
  W : TEdges
  G : GT
  Ws : List ℕ
  Wf : ℕ
  Gs : List ℕ
  Gf : ℕ
  idx : List ℕ
  wlab : ℕ → ℕ × Color
  glab : ℕ → ℕ × Color
  step : ∀ {ls : List TL} {p : ℕ}, p ∈ Ws → RunT W p ls Wf → ∀ {w : Chromogram},
    matchg [] (ls.map Prod.fst) w → ∃ ls' : List TL, matchg [] (ls'.map Prod.fst) w ∧
      ls'.map Prod.snd = ls.map Prod.snd ∧ ∃ i ∈ Gs, RunGT G i ls' Gf
  lok : LabOK 0 (fun s c t s' => gstepB i s c t s' = true) (fun s => gaccB s = true) G Gs Gf glab
  lc : LabCompl 0 (cstepR i) (fun k => k == 1) W Ws Wf idx wlab
  g0 : ∀ t, G c0 t = .nil

/-- the traces of the ring colorings of class `i` (frame order, `R` positions, tags `tg`) -/
def InCls (R : ℕ) (tg : ℕ → Bool) (i : ℕ) (et : List Color) : Prop :=
  ∃ x : ℕ → Color, ∃ σ : ℕ → ℕ, x 0 = 0 ∧ (∀ p, p + 1 < R → x p ≠ x (p + 1)) ∧ x (R - 1) ≠ x 0 ∧
    σ 0 = 0 ∧ (∀ p < R, σ (p + 1) ∈ cstepL i (σ p) (x p) (tg p)) ∧ (σ R == 1) = true ∧
    et = trace ((range R).map x)

/-- the traces of the ring colorings that extend to the wheel (universal automaton run) -/
def GoodU (R : ℕ) (tg : ℕ → Bool) (et : List Color) : Prop :=
  ∃ x : ℕ → Color, ∃ σ : ℕ → Option US, x 0 = 0 ∧ (∀ p, p + 1 < R → x p ≠ x (p + 1)) ∧ x (R - 1) ≠ x 0 ∧
    σ 0 = none ∧ (∀ p < R, ustepB (σ p) (x p) (tg p) (σ (p + 1)) = true) ∧ uaccB (σ R) = true ∧
    et = trace ((range R).map x)

theorem udecL_zero : udecL 0 = none := rfl

theorem perm_fix0 (g : EdgePerm) : g c0 = c0 := by cases g <;> rfl

theorem perm_inj (g : EdgePerm) {a b : Color} (h : g a = g b) : a = b := EdgePerm.apply_injective g h

theorem gU {i k k' : ℕ} {c : Color} {t : Bool} (h : k' < OddCls.OFF) :
    gstepB i k c t k' = true ↔ (k < OddCls.OFF ∧ ustepB (udecL k) c t (udecL k') = true) := by
  simp only [gstepB, if_pos h, Bool.and_eq_true, decide_eq_true_eq]

theorem gC {i k k' : ℕ} {c : Color} {t : Bool} (h : ¬ k' < OddCls.OFF) (hk : k ≠ 0) :
    gstepB i k c t k' = true ↔ ((OddCls.land i).contains ((k' - OddCls.OFF) / 6 % 16) = true ∧
      OddCls.OFF ≤ k ∧ (k - OddCls.OFF) % 6 = (k' - OddCls.OFF) % 6 ∧
      (k - OddCls.OFF) / 6 % 16 = (k' - OddCls.OFF) / 6 % 16 ∧
      (cstepL ((k' - OddCls.OFF) / 6 % 16) ((k - OddCls.OFF) / 96) ((permOf ((k' - OddCls.OFF) % 6))⁻¹ c) t).contains
        ((k' - OddCls.OFF) / 96) = true) := by
  simp only [gstepB, if_neg h, if_neg hk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc]

theorem gC0 {i k' : ℕ} {c : Color} {t : Bool} (h : ¬ k' < OddCls.OFF) :
    gstepB i 0 c t k' = true ↔ ((OddCls.land i).contains ((k' - OddCls.OFF) / 6 % 16) = true ∧
      (cstepL ((k' - OddCls.OFF) / 6 % 16) 0 ((permOf ((k' - OddCls.OFF) % 6))⁻¹ c) t).contains
        ((k' - OddCls.OFF) / 96) = true) := by
  simp only [gstepB, if_neg h, Bool.and_eq_true, ite_true]

theorem gU0 {i k : ℕ} {c : Color} {t : Bool} : gstepB i k c t 0 = false := by
  simp [gstepB, udecL_zero, ustepB_none, OddCls.OFF]

/-- **Split.** An accepting run of the target automaton is a run of `U` or of one permuted landing class. -/
theorem split {i R : ℕ} (hR : 1 ≤ R) {x : ℕ → Color} {tg : ℕ → Bool} {σ : ℕ → ℕ} (hσ0 : σ 0 = 0)
    (hst : ∀ p < R, gstepB i (σ p) (x p) (tg p) (σ (p + 1)) = true) (hacc : gaccB (σ R) = true) :
    (∃ τ : ℕ → Option US, τ 0 = none ∧ (∀ p < R, ustepB (τ p) (x p) (tg p) (τ (p + 1)) = true) ∧
      uaccB (τ R) = true) ∨
    (∃ pp j, j ∈ OddCls.land i ∧ ∃ τ : ℕ → ℕ, τ 0 = 0 ∧
      (∀ p < R, τ (p + 1) ∈ cstepL j (τ p) ((permOf pp)⁻¹ (x p)) (tg p)) ∧ (τ R == 1) = true) := by
  have nz : ∀ p < R, σ (p + 1) ≠ 0 := by
    intro p hp h0; have := hst p hp; rw [h0, gU0] at this; exact absurd this (by decide)
  by_cases h1 : σ 1 < OddCls.OFF
  · -- the universal part
    have inv : ∀ p, 1 ≤ p → p ≤ R → σ p < OddCls.OFF := by
      intro p hp1 hpR
      induction p with
      | zero => omega
      | succ q ih =>
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · exact h1
        · by_contra hlt
          have hs := (gC hlt (nz (q - 1) (by omega) |> fun h => by rwa [show q - 1 + 1 = q by omega] at h)).1
            (hst q (by omega))
          have := ih hq (by omega); omega
    left
    refine ⟨fun p => udecL (σ p), by simp [hσ0, udecL_zero], fun p hp => ?_, ?_⟩
    · exact ((gU (inv (p + 1) (by omega) (by omega))).1 (hst p hp)).2
    · have hl := inv R hR le_rfl
      simpa [gaccB, if_pos hl] using hacc
  · -- a permuted landing class
    have inv : ∀ p, 1 ≤ p → p ≤ R → OddCls.OFF ≤ σ p ∧ (σ p - OddCls.OFF) % 6 = (σ 1 - OddCls.OFF) % 6 ∧
        (σ p - OddCls.OFF) / 6 % 16 = (σ 1 - OddCls.OFF) / 6 % 16 := by
      intro p hp1 hpR
      induction p with
      | zero => omega
      | succ q ih =>
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · exact ⟨Nat.le_of_not_lt h1, rfl, rfl⟩
        obtain ⟨ihl, ihp, ihj⟩ := ih hq (by omega)
        have hz : σ q ≠ 0 := by unfold OddCls.OFF at ihl; omega
        have hs := hst q (by omega)
        by_cases hlt : σ (q + 1) < OddCls.OFF
        · have := ((gU hlt).1 hs).1; omega
        · obtain ⟨-, -, e1, e2, -⟩ := (gC hlt hz).1 hs
          exact ⟨Nat.le_of_not_lt hlt, by omega, by omega⟩
    have hs0 := (gC0 h1).1 (by have := hst 0 (by omega); rwa [hσ0] at this)
    right
    refine ⟨(σ 1 - OddCls.OFF) % 6, (σ 1 - OddCls.OFF) / 6 % 16, by simpa using hs0.1,
      fun p => if p = 0 then 0 else (σ p - OddCls.OFF) / 96, by simp, fun p hp => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos p with rfl | hpos
      · simpa using hs0.2
      · obtain ⟨il, ip, ij⟩ := inv (p + 1) (by omega) (by omega)
        obtain ⟨il0, -, -⟩ := inv p hpos (by omega)
        have hz : σ p ≠ 0 := by unfold OddCls.OFF at il0; omega
        obtain ⟨-, -, -, -, hc⟩ := (gC (Nat.not_lt_of_le il) hz).1 (hst p hp)
        rw [ip, ij] at hc
        simpa [show p ≠ 0 by omega] using hc
    · obtain ⟨il, -, -⟩ := inv R hR le_rfl
      simpa [gaccB, if_neg (Nat.not_lt_of_le il), show R ≠ 0 by omega] using hacc

theorem tgO_zero (R : ℕ) : tgO R 0 = false := by simp [tgO]

/-- **One class step.** -/
theorem cls_step {i R : ℕ} {tg : ℕ → Bool} (htg0 : tg 0 = false) (C : ClsCert i) (hR : 3 ≤ R) {et : List Color}
    (h : InCls R tg i et) {w : Chromogram}
    (hw : matchg [] (et.map (permOf (OddCls.rho i))) w) :
    ∃ et', matchg [] et' w ∧ (GoodU R tg et' ∨ ∃ j ∈ OddCls.land i, ∃ g : EdgePerm, InCls R tg j (et'.map g)) := by
  obtain ⟨x0, σ, hx00, hprop0, hwrap0, hσ0, hσ, hacc, rfl⟩ := h
  set ρ := permOf (OddCls.rho i) with hρ
  set x : ℕ → Color := fun p => ρ (x0 p) with hxdef
  have hx0 : x 0 = 0 := by simp [hxdef, hx00, perm_fix0]
  have hprop : ∀ p, p + 1 < R → x p ≠ x (p + 1) := fun p hp he => hprop0 p hp (perm_inj _ he)
  have hwrap : x (R - 1) ≠ x 0 := fun he => hwrap0 (perm_inj _ he)
  have hσ' : ∀ p < R, σ (p + 1) ∈ cstepR i (σ p) (x p) (tg p) := by
    intro p hp
    have e : (permOf (OddCls.rho i))⁻¹ (x p) = x0 p := by simp [hxdef, hρ]
    simp only [cstepR, e]; exact hσ p hp
  have hw' : matchg [] (trace ((range R).map x)) w := by
    rw [show (range R).map x = ((range R).map x0).map ρ by rw [map_map]; rfl, trace_map]; exact hw
  obtain ⟨q, hq, hrun⟩ := runT_of_color_run C.lc (R := R) (by omega) hx0 hprop hwrap htg0 hσ0 hσ'
    (by simpa using hacc)
  set ls := (range R).map fun k =>
    (x k + (if k + 1 = R then x 0 else x (k + 1)), if k + 1 = R then false else tg (k + 1)) with hls
  have hfst : ls.map Prod.fst = trace ((range R).map x) := by
    rw [hls, trace_range R (by omega), map_map]; rfl
  obtain ⟨ls', hm', hsnd, i', hi', hr'⟩ := C.step hq hrun (w := w) (by rw [hfst]; exact hw')
  have hlen : ls'.length = R := by
    have := congrArg length hsnd; simp [hls] at this; omega
  have hne : ls' ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  obtain ⟨x', hx'0, hlet, -, σ', hσ'0, hσ', hacc'⟩ := color_run_of_runGT C.lok hi' hr' hne
  rw [hlen] at hσ' hacc'
  -- the tags of the landing run are the frame tags
  have htg : ∀ p < R, (if p = 0 then false else (ls'.getD (p - 1) (c0, false)).2) = tg p := by
    intro p hp
    rcases Nat.eq_zero_or_pos p with rfl | hpos
    · simp [htg0]
    · rw [if_neg (by omega), getD_eq_getElem?_getD, getElem?_eq_getElem (by omega), Option.getD_some]
      have e := congrArg (fun l => l[p - 1]?) hsnd
      simp only [getElem?_map, getElem?_eq_getElem (show p - 1 < ls'.length by omega), Option.map_some, hls,
        getElem?_range (show p - 1 < R by omega)] at e
      rw [Option.some.injEq] at e
      rw [e, if_neg (by omega), show p - 1 + 1 = p by omega]
  have hnz := letters_ne_zero C.g0 hr'
  have hlet' : ∀ k (hk : k < R), (ls'[k]'(by omega)).1 = x' k + (if k + 1 = R then x' 0 else x' (k + 1)) := by
    intro k hk
    have := hlet k (by omega)
    simp only [hlen] at this
    exact this
  have hring : ∀ p, p + 1 < R → x' p ≠ x' (p + 1) := by
    intro p hp he
    have := hlet' p (by omega)
    rw [if_neg (by omega), he, Color.add_self] at this
    exact hnz p (by omega) this
  have hwrap' : x' (R - 1) ≠ x' 0 := by
    intro he
    have := hlet' (R - 1) (by omega)
    rw [if_pos (by omega), he, Color.add_self] at this
    exact hnz _ (by omega) this
  have het' : ls'.map Prod.fst = trace ((range R).map x') := by
    rw [trace_range R (by omega)]
    apply ext_getElem (by simp [hlen])
    intro k h1 h2
    rw [getElem_map, getElem_map, getElem_range]
    exact hlet' k (by simpa [hlen] using h1)
  refine ⟨ls'.map Prod.fst, hm', ?_⟩
  have hst : ∀ p < R, gstepB i (σ' p) (x' p) (tg p) (σ' (p + 1)) = true := by
    intro p hp; have := hσ' p hp; simp only at this; rw [htg p hp] at this; exact this
  rcases split (by omega) hσ'0 hst hacc' with ⟨τ, hτ0, hτ, hτa⟩ | ⟨pp, j, hj, τ, hτ0, hτ, hτa⟩
  · exact Or.inl ⟨x', τ, hx'0, hring, hwrap', hτ0, hτ, hτa, het'⟩
  · refine Or.inr ⟨j, hj, (permOf pp)⁻¹, fun p => (permOf pp)⁻¹ (x' p), τ, ?_, ?_, ?_, hτ0, hτ, hτa, ?_⟩
    · simp [hx'0, perm_fix0]
    · intro p hp he; exact hring p hp (perm_inj _ he)
    · intro he; exact hwrap' (perm_inj _ he)
    · rw [het', ← trace_map, map_map]; rfl

/-- **The rounds.** Classes whose steps land in classes of smaller round are in the Kempe co-closure. -/
theorem kc_rounds {P : List Color → Prop} (Cls : ℕ → List Color → Prop) (rd : ℕ → ℕ)
    (hstep : ∀ i et, Cls i et → ∃ g0 : EdgePerm, ∀ w, matchg [] (et.map g0) w →
      ∃ et', matchg [] et' w ∧ (P et' ∨ ∃ j, rd j < rd i ∧ ∃ g : EdgePerm, Cls j (et'.map g))) :
    ∀ i et, Cls i et → KempeCoclosure P et := by
  have key : ∀ n i et, rd i = n → Cls i et → KempeCoclosure P et := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i et hn hc P' hP' hP'et
      obtain ⟨g0, hg0⟩ := hstep i et hc
      obtain ⟨-, w, hw, hall⟩ := hP' (et.map g0) ((hP' et hP'et).1 g0)
      obtain ⟨et', hm, hcase⟩ := hg0 w hw
      have h1 : P' et' := hall et' hm
      rcases hcase with hP | ⟨j, hj, g, hcj⟩
      · exact ⟨et', hP, h1⟩
      · obtain ⟨et'', hP'', hP1''⟩ := ih (rd j) (hn ▸ hj) j _ rfl hcj P' hP' ((hP' et' h1).1 g)
        exact ⟨et'', hP'', hP1''⟩
  exact fun i et => key (rd i) i et rfl

theorem land_round : ∀ i < 11, ∀ j ∈ OddCls.land i, OddCls.round j < OddCls.round i := by decide

/-- **The game.** If every class has its certificate, every class coloring's trace is in the Kempe co-closure of
the traces that extend to the wheel. -/
theorem game (certs : ∀ i, i < 11 → ClsCert i) {R : ℕ} {tg : ℕ → Bool} (htg0 : tg 0 = false) (hR : 3 ≤ R) :
    ∀ i et, (i < 11 ∧ InCls R tg i et) → KempeCoclosure (GoodU R tg) et := by
  refine kc_rounds (fun i et => i < 11 ∧ InCls R tg i et) OddCls.round ?_
  intro i et ⟨hi, hc⟩
  refine ⟨permOf (OddCls.rho i), fun w hw => ?_⟩
  obtain ⟨et', hm, hcase⟩ := cls_step htg0 (certs i hi) hR hc hw
  refine ⟨et', hm, ?_⟩
  rcases hcase with hP | ⟨j, hj, g, hcj⟩
  · exact Or.inl hP
  · have hj11 : j < 11 := by
      have : ∀ i < 11, ∀ j ∈ OddCls.land i, j < 11 := by decide
      exact this i hi j hj
    exact Or.inr ⟨j, land_round i hi j hj, g, hj11, hcj⟩

end Odd
end SymT
end FourColor

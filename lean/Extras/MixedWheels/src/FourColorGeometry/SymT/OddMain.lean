import FourColorGeometry.SymT.OddCerts
import FourColorGeometry.SymT.OddWord
import FourColorGeometry.SymT.OddGood
import FourColorGeometry.SymT.A9Main

/-!
# The wheel with one pentagon and hexagons elsewhere, at every odd hub degree

`not_embed_odd xb b`: odd hub, exactly one odd run of pentagons (blocks `6` / `55`, pairs read as two hexagons with a free middle corner); `not_embed_odd1 k (hk : k % 2 = 0)`: the hub of degree `k + 3` (odd, `≥ 5`) whose neighbors are one pentagon and
`k + 2` hexagons does not embed in a minimal counterexample.

Contract: the spider of `OddGood` (legs = alternate hexagons, feet = every corner except one corner `a` of the
pentagon). A coloring of the contracted map gives a contract coloring of the ring (frame order
`(corner private)^m a`, corners `0`, `a = c1`); its trace is, after a color permutation, the trace of a class of
the four-round game (`OddWord.contract_cls`), and the game's eleven generated Kempe steps (`OddCerts`) put it in
the Kempe co-closure of the traces that extend to the wheel (`OddStep.game`). `ring_of_crun` reads those, backwards
and rotated, as ring traces of the configuration.
-/

namespace FourColor
namespace SymT

open _root_.List Hypermap MW TH TH2 Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse

variable {mid : List Bool} {last : Bool}

/-- **A run of the universal wheel automaton is a ring trace (read backwards).** -/
theorem ring_of_crun (hm : mid ≠ []) {x : ℕ → Color} (hx0 : x 0 = 0)
    (hring : ∀ p, p + 1 < rq mid last + 1 → x p ≠ x (p + 1)) (hwrap : x (rq mid last) ≠ x 0)
    {tg : ℕ → Bool} (htg : ∀ p, 1 ≤ p → p < rq mid last + 1 → tg p = (tagsOf mid last).getD p false)
    {σ : ℕ → Option US} (hσ0 : σ 0 = none)
    (hσ : ∀ p < rq mid last + 1, ustepB (σ p) (x p) (tg p) (σ (p + 1)) = true)
    (hacc : uaccB (σ (rq mid last + 1)) = true) :
    (cpmap (mwProg mid last)).map.RingTrace (cpmap (mwProg mid last)).cpring
      ((trace ((range (rq mid last + 1)).map x)).reverse.rotate (rq mid last - 1)) := by
  have hRge := rq_ge mid last
  set R := rq mid last + 1 with hR
  have hsome : ∀ p, 1 ≤ p → p ≤ R → ∃ s, σ p = some s := by
    intro p h1 h2
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have := hσ q (by omega)
    cases hq : σ (q + 1) with
    | none => rw [hq, ustepB_none] at this; exact absurd this (by decide)
    | some s => exact ⟨s, rfl⟩
  let σ' : ℕ → US := fun p => (σ p).getD ⟨c0, c0, c0, c0, false⟩
  have hσ' : ∀ p, 1 ≤ p → p ≤ R → σ p = some (σ' p) := by
    intro p h1 h2
    obtain ⟨s, hs⟩ := hsome p h1 h2
    simp only [σ', hs, Option.getD_some]
  have h1 := hσ 0 (by omega)
  rw [hσ0, hσ' 1 (le_refl _) (by omega)] at h1
  simp only [ustepB, if_pos, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
  obtain ⟨-, hk0, hff, hnp, hfh, hfx⟩ := h1
  have hs1 : σ' 1 = ⟨(σ' 1).h, (σ' 1).f0, x 0, (σ' 1).f0, false⟩ := by
    rcases hq : σ' 1 with ⟨a1, a2, a3, a4, a5⟩
    rw [hq] at hk0 hff hnp
    simp only at hk0 hff hnp ⊢
    rw [hk0, hff, hnp]
  have hst : ∀ p, 1 ≤ p → p < rq mid last + 1 →
      UStepP (σ' p) (x p) ((tagsOf mid last).getD p false) (σ' (p + 1)) := by
    intro p h1 h2
    have := hσ p h2
    rw [hσ' p h1 (by omega), hσ' (p + 1) (by omega) (by omega), htg p h1 h2] at this
    simpa [ustepB] using this
  have hacc' : UAccP (σ' (rq mid last + 1)) := by
    have := hacc
    rw [hσ' R (by omega) (le_refl _)] at this
    simpa [uaccB] using this
  obtain ⟨col, hw0, hwi, hww, hwr, hhub⟩ := wheel_ext_of_run hs1 hfh hfx hst hacc'
  have hP := proper_of hm hring hwrap hw0 hwi hww hwr hhub
  have hN := ntf_of_ext hP
  have hRT := ringTrace_of_NTf (mw_isConfig mid last hm) hN
  convert hRT using 1
  rw [names_eq_rev R (by omega), trace_rotate, trace_reverse, rotate_rotate,
    show 1 + (R - 3) = rq mid last - 1 by omega]

namespace Odd

variable (xb : List Bool) (b : Bool)

/-- the wheel's tags -/
def tgW (p : ℕ) : Bool := (tagsOf (a9Mid xb b) false).getD p false

/-- block `s` of the frame is a hexagon: the first hexagon, then `xb`, then `b` -/
def btW (s : ℕ) : Bool := (true :: (xb ++ [b])).getD s false

theorem xtags_odd : ∀ (l : List Bool) (j : ℕ), (xtags l).getD (2 * j + 1) false = l.getD j false
  | [], _ => by simp [xtags]
  | a :: l, 0 => by simp [xtags]
  | a :: l, j + 1 => by
    have := xtags_odd l j
    simp only [xtags, flatMap_cons] at this ⊢
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by ring]
    simpa [getD_eq_getElem?_getD] using this

theorem tgW_even {p : ℕ} (hp : p < 2 * xb.length + 5) (he : p % 2 = 0) : tgW xb b p = false :=
  tag_even xb b hp he

theorem tgW_odd {s : ℕ} (hs : s < xb.length + 2) : tgW xb b (2 * s + 1) = btW xb b s := by
  unfold tgW btW
  rw [tags_a9]
  rcases (show s = 0 ∨ (1 ≤ s ∧ s ≤ xb.length) ∨ s = xb.length + 1 by omega) with rfl | ⟨h1, h2⟩ | rfl
  · rfl
  · obtain ⟨j, rfl⟩ : ∃ j, s = j + 1 := ⟨s - 1, by omega⟩
    rw [append_assoc, getD_append_right _ _ _ _ (by simp; omega), getD_append _ _ _ _ (by simp [xtags_len]; omega),
      show 2 * (j + 1) + 1 - [false, true].length = 2 * j + 1 by simp; omega, xtags_odd]
    simp only [getD_cons_succ]
    rw [getD_append _ _ _ _ (by omega)]
  · rw [getD_append_right _ _ _ _ (by simp [xtags_len])]
    simp [xtags_len]
    rw [show 2 * (xb.length + 1) - (2 * xb.length + 1) = 1 by omega]
    simp

theorem sylS_list : ∀ (l r : List Bool), sylS (fun s => (l ++ r).getD s false) l.length = (faces l).length := by
  intro l
  induction l using List.reverseRecOn with
  | nil => intro r; simp [sylS, faces]
  | append_singleton l a ih =>
    intro r
    have h1 := ih (a :: r)
    rw [length_append, length_singleton, sylS, show l ++ [a] ++ r = l ++ (a :: r) by simp, h1,
      getD_append_right _ _ _ _ le_rfl, Nat.sub_self, faces_append]
    cases a <;> simp [faces]

theorem sylS_btW : sylS (btW xb b) (xb.length + 2) = (a9Mid xb b).length + 1 := by
  have := sylS_list (true :: (xb ++ [b])) []
  simp only [append_nil, length_cons, length_append, length_singleton, length_nil] at this
  unfold btW
  rw [show xb.length + 2 = xb.length + (0 + 1) + 1 by omega, this, faces_cons, a9Mid]
  simp [faces]

/-- the extending traces, read backwards, are rotated ring traces -/
theorem odd_ring (t : List Color) (h : GoodU (2 * xb.length + 5) (tgW xb b) t.reverse) :
    ∃ y, (cpmap (mwProg (a9Mid xb b) false)).map.RingTrace (cpmap (mwProg (a9Mid xb b) false)).cpring y ∧
      t = y.rotate 2 := by
  obtain ⟨x, σ, hx0, hprop, hwrap, hσ0, hσ, hacc, ht⟩ := h
  have hrq : rq (a9Mid xb b) false + 1 = 2 * xb.length + 5 := hR_a9 xb b
  have hRT := ring_of_crun (mid := a9Mid xb b) (last := false) (a9Mid_ne _ _) hx0
    (by rw [hrq]; exact hprop) (by rw [show rq (a9Mid xb b) false = 2 * xb.length + 5 - 1 by omega]; exact hwrap)
    (tg := tgW xb b) (fun p _ _ => rfl) hσ0 (by rw [hrq]; exact hσ)
    (by rw [hrq]; exact hacc)
  rw [hrq, ← ht, List.reverse_reverse] at hRT
  refine ⟨_, hRT, ?_⟩
  have htl : t.length = 2 * xb.length + 5 := by
    have := congrArg length ht; simp [trace_eq_zipWith] at this; omega
  rw [rotate_rotate, show rq (a9Mid xb b) false - 1 + 2 = t.length by omega, rotate_length]

/-- **The Kempe argument, read in the port's ring order.** -/
theorem kc_posO (hodd : (xb ++ [b]).count true % 2 = 1) (h5 : 3 ≤ (a9Mid xb b).length) {Q : ℕ → Color}
    (hev : ∀ p, p + 2 < 2 * xb.length + 5 → p % 2 = 0 → Q p = c0)
    (hprop : ∀ p, p + 1 < 2 * xb.length + 5 → Q p ≠ Q (p + 1))
    (ha : Q (2 * xb.length + 4) = c1) :
    KempeCoclosure ((cpmap (mwProg (a9Mid xb b) false)).map.RingTrace
        (cpmap (mwProg (a9Mid xb b) false)).cpring)
      (trace ((range (2 * xb.length + 5)).map fun x => Q (posn (2 * xb.length + 5) x))) := by
  set R := 2 * xb.length + 5 with hR
  set κ := trace ((range R).map Q) with hκ
  have hz : Contract (xb.length + 2) Q :=
    ⟨fun p h1 h2 => hev p (by omega) h2, fun p h => hprop p (by omega), by
      rw [show 2 * (xb.length + 2) = 2 * xb.length + 4 by ring]; exact ha⟩
  have hS := sylS_btW xb b
  have hml := a9Mid_len xb b
  have hcnt : (xb ++ [b]).count true = xb.count true + (if b then 1 else 0) := by cases b <;> simp
  obtain ⟨g, i, hi, hc⟩ := contract_cls (m := xb.length + 2) (bt := btW xb b) (by omega) (by omega)
    (by rw [hS, hml]; rw [hcnt] at hodd; split_ifs at hml hodd ⊢ <;> omega) hz (tg := tgW xb b)
    (fun s hs => tgW_even xb b (by omega) (by omega)) (fun s hs => tgW_odd xb b hs)
  rw [show 2 * (xb.length + 2) + 1 = R by omega] at hc
  have hi11 : i < 11 := by simp [cI] at hi; omega
  have h1 : KempeCoclosure (GoodU R (tgW xb b)) κ :=
    kc_map g (game certs (tgW_even xb b (by omega) rfl) (by omega) i _ ⟨hi11, hc⟩)
  have h2 := ValencyLowering.coclosure_reverse h1
  have hκl : κ.length = R := by simp [hκ, trace_eq_zipWith]
  have hname : trace ((range R).map fun x => Q (posn R x)) = κ.reverse.rotate (R - 2) := by
    rw [names_eq_rev R (by omega), trace_rotate, trace_reverse, rotate_rotate,
      show 1 + (R - 3) = R - 2 by omega]
  rw [hname]
  apply Sym.kempeCoclosure_of_rotate 2 (Q := fun t => GoodU R (tgW xb b) t.reverse)
  · intro x hx; exact odd_ring xb b x hx
  · rw [rotate_rotate, show R - 2 + 2 = κ.reverse.length by simp [hκl]; omega, rotate_length]
    exact h2

end Odd

variable (xb : List Bool) (b : Bool)

/-- the wheel `6 · faces (xb ++ [b]) · 5` with its spider contract -/
def cfOdd : Config := cfT2 (a9Mid xb b) false (LO xb b) (FA xb) (chA xb b)

theorem hchR_odd : ∀ i < 4, rq (a9Mid xb b) false + 1 ≤ chA xb b i ∨
    rq (a9Mid xb b) false + 1 ≤ chA xb b (i + 1) := by
  intro i _; left; rw [rq_a9]; simp [chA]; omega

/-- **The coclosure condition.** -/
theorem odd_hco (hodd : (xb ++ [b]).count true % 2 = 1) (h5 : 3 ≤ (a9Mid xb b).length) : ∀ et : List Color,
    (cfmap (cfOdd xb b)).map.CcRingTrace (cfcontract (cfOdd xb b)) (cfring (cfOdd xb b)).reverse et →
    KempeCoclosure ((cfmap (cfOdd xb b)).map.RingTrace (cfring (cfOdd xb b)).reverse) et := by
  intro et ⟨c, hc', het⟩
  change (cpmap (mwProg (a9Mid xb b) false)).map.CcColoring
    (listMask (cfcontractMask (cfT2 (a9Mid xb b) false (LO xb b) (FA xb) (chA xb b)))
      (ctrenum (mwProg (a9Mid xb b) false))) c at hc'
  change et = trace ((cpmap (mwProg (a9Mid xb b) false)).cpring.reverse.reverse.map c) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (mwProg (a9Mid xb b) false)).map.RingTrace
    (cpmap (mwProg (a9Mid xb b) false)).cpring.reverse.reverse) et
  rw [List.reverse_reverse, het]
  obtain ⟨g, hmap, hleg, hadj, hwr⟩ := TH3.t3_cc_ring (a9Mid_ne xb b) (hchR_odd xb b) hc'
  erw [hmap]
  have hR : rq (a9Mid xb b) false + 1 = 2 * xb.length + 5 := hR_a9 xb b
  rw [hR] at hleg hadj hwr ⊢
  set R := 2 * xb.length + 5 with hRdef
  set H := g (R + ((a9Mid xb b).length + 2))
  have foot : ∀ x, x < R → FA xb x = true → g x = H := by
    intro x hx hf
    obtain ⟨j, hj, hl, hw⟩ := foot_leg_odd xb b (by omega) hf
    rw [hR] at hw
    exact hleg j hj hl x hx hf hw
  let P : ℕ → Color := fun p => H + g (posn R p)
  have hPev : ∀ p, p + 2 < R → p % 2 = 0 → P p = c0 := by
    intro p hp he
    have : FA xb (posn R p) = true := by
      rw [FA_iff]; unfold posn; split_ifs <;> omega
    simp only [P]; rw [foot _ (by unfold posn; split_ifs <;> omega) this]; exact add_self_A H
  have hPne : ∀ p, p + 1 < R → P p ≠ P (p + 1) := by
    intro p hp he
    have e := add_cancel_A _ _ _ he
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ 3 ≤ p by omega) with rfl | rfl | rfl | h3
    · exact hadj 2 (by omega) (by omega) (by simpa [posn] using e)
    · exact hadj 1 (by omega) (by omega) (by simpa [posn] using e)
    · apply hwr
      have : posn R 3 = R - 1 := by unfold posn; split_ifs <;> omega
      simpa [posn, this] using e
    · have h1 : posn R p = R + 2 - p := by unfold posn; split_ifs <;> omega
      have h2 : posn R (p + 1) = R + 2 - p - 1 := by unfold posn; split_ifs <;> omega
      rw [h1, h2] at e
      exact hadj (R + 2 - p) (by omega) (by omega) e
  have hPw : P (R - 1) ≠ P 0 := by
    intro he
    have e := add_cancel_A _ _ _ he
    have h1 : posn R (R - 1) = 3 := by unfold posn; split_ifs <;> omega
    rw [h1] at e
    exact hadj 3 (by omega) (by omega) (by simpa [posn] using e)
  have hP0 : P 0 = c0 := hPev 0 (by omega) rfl
  obtain ⟨π, hπ⟩ := pick_perm (P (R - 1)) (by rw [← hP0]; exact hPw)
  let Q : ℕ → Color := fun p => π (P p)
  have hkc := Odd.kc_posO xb b hodd h5 (Q := Q)
    (fun p hp he => by simp only [Q]; rw [hPev p hp he]; rfl)
    (fun p hp he => hPne p hp (EdgePerm.apply_injective π he))
    (by rw [show 2 * xb.length + 4 = R - 1 by omega]; exact hπ)
  have e : (range R).map (fun x => Q (posn R x)) = (((range R).map g).map (H + ·)).map π := by
    rw [map_map, map_map]
    apply map_congr_left
    intro x hx
    simp only [Q, P, Function.comp, posn_posn (show 3 ≤ R by omega) (mem_range.mp hx)]
  have key : KempeCoclosure ((cpmap (mwProg (a9Mid xb b) false)).map.RingTrace
      (cpmap (mwProg (a9Mid xb b) false)).cpring) ((trace ((range R).map g)).map π) := by
    rw [show (trace ((range R).map g)).map π = trace ((range R).map (fun x => Q (posn R x))) by
      rw [e, trace_map, trace_map_add]]
    exact hkc
  intro P₁ hP₁ hP₁et
  exact key P₁ hP₁ ((hP₁ _ hP₁et).1 π)

/-- **One odd run of pentagons, odd hub.** A face of odd degree `≥ 5` whose neighbors are pentagons and
hexagons, with exactly one run of consecutive pentagons of odd length and at least one hexagon, does not embed in a
minimal counter-example. Around the hub: a hexagon, the blocks `xb` and `b` (`true` = a hexagon, `false` = two
adjacent pentagons), then the pentagon. -/
theorem not_embed_odd (hodd : (xb ++ [b]).count true % 2 = 1) (h5 : 3 ≤ (a9Mid xb b).length)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfOdd xb b)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfOdd xb b)).map Gm h
      {z | (cfmap (cfOdd xb b)).map.Kernel (cfring (cfOdd xb b)) z}) : False :=
  not_embed_t2_of_coclosure (good_odd xb b) (odd_hco xb b hodd h5) hmin hpre

/-- **One pentagon, hexagons elsewhere, odd hub.** A face of odd degree `k + 3 ≥ 5` whose neighbors are one
pentagon and `k + 2` hexagons does not embed in a minimal counter-example. -/
theorem not_embed_odd1 (k : ℕ) (hk : k % 2 = 0) (hk2 : 2 ≤ k)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfOdd (replicate k true) true)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfOdd (replicate k true) true)).map Gm h
      {z | (cfmap (cfOdd (replicate k true) true)).map.Kernel (cfring (cfOdd (replicate k true) true)) z}) : False :=
  not_embed_odd (replicate k true) true (by simp [count_replicate]; omega)
    (by rw [a9Mid_len]; simp [count_replicate]; omega) hmin hpre

end SymT
end FourColor

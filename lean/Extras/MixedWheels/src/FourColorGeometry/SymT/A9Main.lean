import FourColorGeometry.SymT.A9Lab
import FourColorGeometry.SymT.A9Ring
import FourColorGeometry.SymT.A9Good
import FourColorGeometry.TH3.W3Ring
import FourColorGeometry.Sym.KcRot
import FourColorGeometry.ValencyLoweringMirror

/-!
# Winn's wheels with an even hub are reducible (A9): `6 5 6 X` and `6 5 5 5 X`-type wheels

`b = true` gives the lone pentagon `6 5 6 X`; `b = false` replaces that hexagon by a pair, so the hub sees one
odd run of at least three pentagons, a hexagon on one side, and blocks `6` / `55` elsewhere (`not_embed_a9g`).

The hub's neighbors read, in cyclic order, a hexagon, a pentagon, a hexagon and then any sequence `X`
of hexagons and pairs of adjacent pentagons, with an odd number of hexagons in `X` (so the hub degree
is even). The contract is a pure spider: legs = the even wheel faces, feet = every even ring position
except the one next to the lone pentagon.

A coloring of the contracted map gives, after a color shift and an edge permutation, a ring word
`0 pC 0 (x 0)^m pA c1` (frame order). The generated tagged Kempe step `A9C.step` (one step, every
hub at once) moves every chromogram of its trace to a trace accepted by the universal wheel automaton;
`ring_of_runGT` reads that as a ring trace of the configuration, backwards; `coclosure_reverse` and a
rotation bring it to the port's ring order.
-/

namespace FourColor
namespace SymT

open _root_.List Hypermap MW TH TH2 Color

variable (xb : List Bool) (b : Bool)

/-- the wheel `6 5 6 X` with its spider contract -/
def cfA9 : Config := cfT2 (a9Mid xb b) false (LA xb b) (FA xb) (chA xb b)

/-- the tags read by the step: the tag of the position after each trace letter -/
def tagL : List Bool :=
  (range (2 * xb.length + 5)).map fun k =>
    if k + 1 = 2 * xb.length + 5 then false else (tagsOf (a9Mid xb b) false).getD (k + 1) false

theorem posn_posn {R x : ℕ} (hR : 3 ≤ R) (hx : x < R) : posn R (posn R x) = x := by
  unfold posn; split_ifs <;> omega

/-- the good traces: read by an accepting run of the generated wheel trace automaton, A9 tags -/
def A9Good' (t : List Color) : Prop :=
  ∃ ls : List TL, ∃ i ∈ A9C.Gs, RunGT A9C.G i ls 9 ∧ ls.map Prod.snd = tagL xb b ∧ t = ls.map Prod.fst

theorem a9_ring (t : List Color) (h : A9Good' xb b t.reverse) :
    ∃ y, (cpmap (mwProg (a9Mid xb b) false)).map.RingTrace (cpmap (mwProg (a9Mid xb b) false)).cpring y ∧
      t = y.rotate 2 := by
  obtain ⟨ls, i, hi, hr, htg, ht⟩ := h
  have hrq := rq_a9 xb b
  have hlen : ls.length = rq (a9Mid xb b) false + 1 := by
    have := congrArg length htg; simp [tagL] at this; omega
  have htag : ∀ k (hk : k < ls.length), k + 1 < ls.length →
      ls[k].2 = (tagsOf (a9Mid xb b) false).getD (k + 1) false := by
    intro k hk hk1
    have e := congrArg (fun l => l[k]?) htg
    simp only [getElem?_map, getElem?_eq_getElem hk, tagL, getElem?_range (show k < 2 * xb.length + 5 by omega),
      Option.map_some] at e
    rw [if_neg (by omega)] at e
    exact Option.some.inj e
  have hRT := ring_of_runGT A9C.gLabOK A9C.G_c0 (a9Mid_ne xb b) hi hr hlen htag
  rw [← ht, List.reverse_reverse] at hRT
  refine ⟨_, hRT, ?_⟩
  have htl : t.length = 2 * xb.length + 5 := by
    have := congrArg length ht; simp at this; omega
  rw [rotate_rotate, show rq (a9Mid xb b) false - 1 + 2 = t.length by omega, rotate_length]

/-- **The Kempe step, read in the port's ring order.** For a frame-order ring coloring `Q` of the contract
shape (`0` on even positions up to `R - 3`, `c1` at `R - 1`, proper), the name-order trace lies in the
Kempe co-closure of the ring traces. -/
theorem kc_pos (hpar : (xb ++ [b]).count true % 2 = 0) {Q : ℕ → Color}
    (hev : ∀ p, p ≤ 2 * xb.length + 2 → p % 2 = 0 → Q p = c0)
    (hprop : ∀ p, p + 1 < 2 * xb.length + 5 → Q p ≠ Q (p + 1))
    (hwrap : Q (2 * xb.length + 4) ≠ Q 0) (ha : Q (2 * xb.length + 4) = c1) :
    KempeCoclosure ((cpmap (mwProg (a9Mid xb b) false)).map.RingTrace (cpmap (mwProg (a9Mid xb b) false)).cpring)
      (trace ((range (2 * xb.length + 5)).map fun x => Q (posn (2 * xb.length + 5) x))) := by
  set R := 2 * xb.length + 5 with hR
  set κ := trace ((range R).map Q) with hκ
  have hod : ∀ p, p ≤ 2 * xb.length + 3 → p % 2 = 1 → Q p ≠ c0 := by
    intro p hp ho he
    apply hprop (p - 1) (by omega)
    rw [hev (p - 1) (by omega) (by omega), show p - 1 + 1 = p by omega, he]
  -- step 1: the generated certificate
  have h1 : KempeCoclosure (A9Good' xb b) κ := by
    intro P' hP' hκP
    obtain ⟨-, w, hw, hall⟩ := hP' κ hκP
    obtain ⟨i, hi, hrun⟩ := runT_of_color_run A9C.wLabCompl (R := R) (by omega) (x := Q)
      (tg := fun p => (tagsOf (a9Mid xb b) false).getD p false) (hev 0 (by omega) rfl) hprop
      (by rw [show R - 1 = 2 * xb.length + 4 by omega]; exact hwrap)
      (tag_even xb b (p := 0) (by omega) rfl) (σ := wsig xb b R) (by simp [wsig])
      (a9_wrun xb b hev hod ha) (a9_wacc xb b hpar)
    have hfst : ((range R).map fun k =>
        (Q k + (if k + 1 = R then Q 0 else Q (k + 1)),
          if k + 1 = R then false else (tagsOf (a9Mid xb b) false).getD (k + 1) false)).map Prod.fst = κ := by
      rw [hκ, trace_range R (by omega), map_map]; rfl
    obtain ⟨ls', hm', hsnd, i', hi', hr'⟩ := A9C.step hi hrun (w := w) (by rw [hfst]; exact hw)
    refine ⟨ls'.map Prod.fst, ⟨ls', i', hi', hr', ?_, rfl⟩, hall _ hm'⟩
    rw [hsnd, map_map]; rfl
  -- step 2: read backwards
  have h2 := ValencyLowering.coclosure_reverse h1
  -- step 3: rotate to the port's order
  have hκl : κ.length = R := by simp [hκ, trace_eq_zipWith]
  have hname : trace ((range R).map fun x => Q (posn R x)) = κ.reverse.rotate (R - 2) := by
    rw [names_eq_rev R (by omega), trace_rotate, trace_reverse, rotate_rotate,
      show 1 + (R - 3) = R - 2 by omega]
  rw [hname]
  apply Sym.kempeCoclosure_of_rotate 2 (Q := fun t => A9Good' xb b t.reverse)
  · intro x hx; exact a9_ring xb b x hx
  · rw [rotate_rotate, show R - 2 + 2 = κ.reverse.length by simp [hκl]; omega, rotate_length]
    exact h2

theorem pick_perm : ∀ a : Color, a ≠ c0 → ∃ g : EdgePerm, g a = c1 := by decide

theorem add_cancel_A : ∀ a x y : Color, a + x = a + y → x = y := by decide

theorem add_self_A : ∀ a : Color, a + a = c0 := by decide

theorem hchR_a9 : ∀ i < 4, rq (a9Mid xb b) false + 1 ≤ chA xb b i ∨ rq (a9Mid xb b) false + 1 ≤ chA xb b (i + 1) := by
  intro i _; left; rw [rq_a9]; simp [chA]; omega

/-- **The coclosure condition.** -/
theorem a9_hco (hpar : (xb ++ [b]).count true % 2 = 0) : ∀ et : List Color,
    (cfmap (cfA9 xb b)).map.CcRingTrace (cfcontract (cfA9 xb b)) (cfring (cfA9 xb b)).reverse et →
    KempeCoclosure ((cfmap (cfA9 xb b)).map.RingTrace (cfring (cfA9 xb b)).reverse) et := by
  intro et ⟨c, hc', het⟩
  change (cpmap (mwProg (a9Mid xb b) false)).map.CcColoring
    (listMask (cfcontractMask (cfT2 (a9Mid xb b) false (LA xb b) (FA xb) (chA xb b)))
      (ctrenum (mwProg (a9Mid xb b) false))) c at hc'
  change et = trace ((cpmap (mwProg (a9Mid xb b) false)).cpring.reverse.reverse.map c) at het
  rw [List.reverse_reverse] at het
  change KempeCoclosure ((cpmap (mwProg (a9Mid xb b) false)).map.RingTrace
    (cpmap (mwProg (a9Mid xb b) false)).cpring.reverse.reverse) et
  rw [List.reverse_reverse, het]
  obtain ⟨g, hmap, hleg, hadj, hwr⟩ := TH3.t3_cc_ring (a9Mid_ne xb b) (hchR_a9 xb b) hc'
  erw [hmap]
  have hR : rq (a9Mid xb b) false + 1 = 2 * xb.length + 5 := hR_a9 xb b
  rw [hR] at hleg hadj hwr ⊢
  set R := 2 * xb.length + 5 with hRdef
  set H := g (R + ((a9Mid xb b).length + 2))
  -- every foot has the hub color
  have foot : ∀ x, x < R → FA xb x = true → g x = H := by
    intro x hx hf
    obtain ⟨j, hj, hl, hw⟩ := foot_leg xb b hpar hx hf
    rw [hR] at hw
    exact hleg j hj hl x hx hf hw
  -- the frame-order word
  let P : ℕ → Color := fun p => H + g (posn R p)
  have hPev : ∀ p, p ≤ 2 * xb.length + 2 → p % 2 = 0 → P p = c0 := by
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
  have hkc := kc_pos xb b hpar (Q := Q)
    (fun p hp he => by simp only [Q]; rw [hPev p hp he]; rfl)
    (fun p hp he => hPne p hp (EdgePerm.apply_injective π he))
    (fun he => hPw (EdgePerm.apply_injective π (by rw [show R - 1 = 2 * xb.length + 4 by omega]; exact he)))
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

/-- **Winn's wheels (A9), both halves.** Frame `C X A' L`: hexagon `C`, blocks `X`, last block `A'` (`b = true`:
a hexagon, `b = false`: two pentagons), lone pentagon `L`; even number of hexagons in `X A'` (even hub).
A face whose neighbors are, in cyclic order, a hexagon, a pentagon, a hexagon
and then any sequence `X` of hexagons (`true`) and pairs of adjacent pentagons (`false`) with an odd
number of hexagons (so its degree is even) does not embed in a minimal counter-example. -/
theorem not_embed_a9g (hpar : (xb ++ [b]).count true % 2 = 0)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfA9 xb b)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfA9 xb b)).map Gm h
      {z | (cfmap (cfA9 xb b)).map.Kernel (cfring (cfA9 xb b)) z}) : False :=
  not_embed_t2_of_coclosure (good_a9 xb b hpar) (a9_hco xb b hpar) hmin hpre

/-- **Winn's wheels `6 5 6 X` (A9), the lone-pentagon half.** -/
theorem not_embed_a9 (hodd : xb.count true % 2 = 1)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap (cfA9 xb true)).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfA9 xb true)).map Gm h
      {z | (cfmap (cfA9 xb true)).map.Kernel (cfring (cfA9 xb true)) z}) : False :=
  not_embed_a9g xb true (by rw [count_append]; simp; omega) hmin hpre

end SymT
end FourColor

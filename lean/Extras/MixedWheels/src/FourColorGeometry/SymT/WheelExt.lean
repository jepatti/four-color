import FourColorGeometry.MW.MWExt

/-!
# The universal wheel automaton (color level): what an accepting run means

A wheel of pentagons and hexagons around a hub is read along its ring, position by position
(positions as in `MW`: position 0 is the corner between the last face and face 0, face 0 is a hexagon
with private position 1, face `i ≥ 1` meets positions `2 + Sp (i-1) … 2 + Sp i`). Every ring position
carries a tag: `true` for the private vertex of a hexagon, `false` for a corner. The tag sequence of
the word `(mid, last)` is `tagsOf mid last`.

The automaton guesses the hub color `h` and the face colors as it goes: a state holds `h`, the color
`f0` of face 0, the color `k0` of position 0, the color `f` of the open face, and whether the open face
has read its private vertex. `wheel_ext_of_run`: an accepting run gives exactly the hypotheses of
`MW.proper_of`, so the ring coloring extends to the wheel.
-/

namespace FourColor
namespace SymT

open _root_.List MW Color

/-- a state of the wheel automaton -/
structure US where
  h : Color
  f0 : Color
  k0 : Color
  f : Color
  np : Bool
deriving DecidableEq, Repr

/-- one step: read ring color `c` with tag `t` -/
def UStepP (s : US) (c : Color) (t : Bool) (s' : US) : Prop :=
  s.f ≠ c ∧ s'.h = s.h ∧ s'.f0 = s.f0 ∧ s'.k0 = s.k0 ∧
  (t = true → s.np = false ∧ s'.f = s.f ∧ s'.np = true) ∧
  (t = false → s'.np = false ∧ s'.f ≠ s.h ∧ s'.f ≠ s.f ∧ s'.f ≠ c)

instance (s : US) (c : Color) (t : Bool) (s' : US) : Decidable (UStepP s c t s') := by
  unfold UStepP; infer_instance

/-- acceptance: the last face meets position 0 and face 0 -/
def UAccP (s : US) : Prop := s.f ≠ s.k0 ∧ s.f ≠ s.f0

instance (s : US) : Decidable (UAccP s) := by unfold UAccP; infer_instance

/-- tags of one face after face 0: its left corner, then its private vertex if it is a hexagon -/
def blk (b : Bool) : List Bool := if b then [false, true] else [false]

/-- the tag sequence of the wheel `(mid, last)`, one tag per ring position -/
def tagsOf (mid : List Bool) (last : Bool) : List Bool := false :: true :: (mid ++ [last]).flatMap blk

theorem length_flatMap_blk : ∀ l : List Bool, (l.flatMap blk).length = (l.map pk).sum
  | [] => rfl
  | b :: l => by
    rw [flatMap_cons, length_append, length_flatMap_blk l, map_cons, sum_cons]
    cases b <;> simp [blk, pk]

theorem tagsOf_length (mid : List Bool) (last : Bool) : (tagsOf mid last).length = rq mid last + 1 := by
  simp only [tagsOf, length_cons, length_flatMap_blk, map_append, sum_append, rq]
  simp; omega

variable {mid : List Bool} {last : Bool}

theorem tags_corner {i : ℕ} (hi : i < mid.length + 1) : (tagsOf mid last).getD (2 + Sp mid last i) false = false := by
  have hd : (mid ++ [last]) = (mid ++ [last]).take i ++ (mid ++ [last]).drop i := (take_append_drop _ _).symm
  obtain ⟨b, rest, hb⟩ : ∃ b rest, (mid ++ [last]).drop i = b :: rest := by
    cases h : (mid ++ [last]).drop i with
    | nil => rw [drop_eq_nil_iff] at h; simp at h; omega
    | cons b rest => exact ⟨b, rest, rfl⟩
  have hfl : (mid ++ [last]).flatMap blk =
      ((mid ++ [last]).take i).flatMap blk ++ (blk b ++ rest.flatMap blk) := by
    conv_lhs => rw [hd, hb]
    rw [flatMap_append, flatMap_cons]
  have hl : (((mid ++ [last]).take i).flatMap blk).length = Sp mid last i := by
    rw [length_flatMap_blk]; rfl
  simp only [tagsOf, hfl, getD_eq_getElem?_getD]
  rw [show 2 + Sp mid last i = (Sp mid last i) + 1 + 1 by omega, getElem?_cons_succ, getElem?_cons_succ,
    getElem?_append_right (by omega), show Sp mid last i - (((mid ++ [last]).take i).flatMap blk).length = 0 by omega]
  cases b <;> simp [blk]

theorem tags_private {i : ℕ} (hi : i < mid.length + 1) (hb : (mid ++ [last]).getD i true = true) :
    (tagsOf mid last).getD (3 + Sp mid last i) false = true := by
  have hd : (mid ++ [last]) = (mid ++ [last]).take i ++ (mid ++ [last]).drop i := (take_append_drop _ _).symm
  obtain ⟨b, rest, hbr⟩ : ∃ b rest, (mid ++ [last]).drop i = b :: rest := by
    cases h : (mid ++ [last]).drop i with
    | nil => rw [drop_eq_nil_iff] at h; simp at h; omega
    | cons b rest => exact ⟨b, rest, rfl⟩
  have hbb : b = true := by
    have : (mid ++ [last]).getD i true = b := by
      rw [getD_eq_getElem?_getD, ← head?_drop, hbr]; rfl
    rw [← this, hb]
  subst hbb
  have hfl : (mid ++ [last]).flatMap blk =
      ((mid ++ [last]).take i).flatMap blk ++ (blk true ++ rest.flatMap blk) := by
    conv_lhs => rw [hd, hbr]
    rw [flatMap_append, flatMap_cons]
  have hl : (((mid ++ [last]).take i).flatMap blk).length = Sp mid last i := by
    rw [length_flatMap_blk]; rfl
  simp only [tagsOf, hfl, getD_eq_getElem?_getD]
  rw [show 3 + Sp mid last i = (Sp mid last i + 1) + 1 + 1 by omega, getElem?_cons_succ, getElem?_cons_succ,
    getElem?_append_right (by omega), show Sp mid last i + 1 - (((mid ++ [last]).take i).flatMap blk).length = 1 by omega]
  simp [blk]

theorem tags_one : (tagsOf mid last).getD 1 false = true := rfl

/-- **An accepting run gives the hypotheses of `MW.proper_of`.** -/
theorem wheel_ext_of_run {x : ℕ → Color} {σ : ℕ → US} {h f0 : Color}
    (hs1 : σ 1 = ⟨h, f0, x 0, f0, false⟩) (hf0h : f0 ≠ h) (hf0x : f0 ≠ x 0)
    (hst : ∀ p, 1 ≤ p → p < rq mid last + 1 →
      UStepP (σ p) (x p) ((tagsOf mid last).getD p false) (σ (p + 1)))
    (hacc : UAccP (σ (rq mid last + 1))) :
    ∃ col : ℕ → Color,
      (col 0 ≠ x 0 ∧ col 0 ≠ x 1 ∧ col 0 ≠ x 2) ∧
      (∀ i, 1 ≤ i → i < mid.length + 2 → ∀ q, 2 + Sp mid last (i - 1) ≤ q →
        q ≤ 2 + Sp mid last i → col i ≠ fw (rq mid last + 1) x q) ∧
      (∀ i, i + 1 < mid.length + 2 → col i ≠ col (i + 1)) ∧
      col (mid.length + 1) ≠ col 0 ∧
      (∀ i < mid.length + 2, h ≠ col i) := by
  set R := rq mid last + 1 with hR
  have hRge : mid.length + 3 ≤ R := by have := rq_ge mid last; omega
  have hSpR : 2 + Sp mid last (mid.length + 1) = R := by
    rw [Sp_full]; have := rq_ge mid last; omega
  -- invariants
  have inv : ∀ p, 1 ≤ p → p ≤ R → (σ p).h = h ∧ (σ p).f0 = f0 ∧ (σ p).k0 = x 0 := by
    intro p hp1 hpR
    induction p with
    | zero => omega
    | succ p ih =>
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · rw [hs1]; exact ⟨rfl, rfl, rfl⟩
      · obtain ⟨i1, i2, i3⟩ := ih hp (by omega)
        obtain ⟨-, e1, e2, e3, -⟩ := hst p hp (by omega)
        exact ⟨e1.trans i1, e2.trans i2, e3.trans i3⟩
  have step := fun p (h1 : 1 ≤ p) (h2 : p < R) => hst p h1 h2
  -- face 0
  have hσ2 : (σ 2).f = f0 := by
    obtain ⟨-, -, -, -, ht, -⟩ := step 1 le_rfl (by omega)
    rw [(ht tags_one).2.1, hs1]
  -- the face colors
  let col : ℕ → Color := fun i => if i = 0 then f0 else (σ (3 + Sp mid last (i - 1))).f
  have col0 : col 0 = f0 := by simp [col]
  have colS : ∀ i, 1 ≤ i → col i = (σ (3 + Sp mid last (i - 1))).f := by
    intro i hi; simp [col, show i ≠ 0 by omega]
  have hspi : ∀ i, 1 ≤ i → i < mid.length + 2 → 2 + Sp mid last i ≤ R := by
    intro i _ hi; rw [← hSpR]; have := Sp_mono (mid := mid) (last := last) (show i ≤ mid.length + 1 by omega); omega
  -- inside face i the open face color is col i
  have key : ∀ i, 1 ≤ i → i < mid.length + 2 → ∀ p, 3 + Sp mid last (i - 1) ≤ p → p ≤ 2 + Sp mid last i →
      (σ p).f = col i := by
    intro i hi1 hi2 p hp1 hp2
    have hsucc := Sp_succ (mid := mid) (last := last) (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hsucc
    rcases Nat.lt_or_ge p (4 + Sp mid last (i - 1)) with hp | hp
    · rw [show p = 3 + Sp mid last (i - 1) by omega, colS i hi1]
    · -- the face is a hexagon and p = 4 + Sp (i-1)
      have hb : (mid ++ [last]).getD (i - 1) true = true := by
        cases hgb : (mid ++ [last]).getD (i - 1) true with
        | true => rfl
        | false => rw [hgb] at hsucc; simp [pk] at hsucc; omega
      have hpk : pk ((mid ++ [last]).getD (i - 1) true) = 2 := by rw [hb]; rfl
      have hp' : p = 3 + Sp mid last (i - 1) + 1 := by omega
      have hlt : 3 + Sp mid last (i - 1) < R := by have := hspi i hi1 hi2; omega
      obtain ⟨-, -, -, -, ht, -⟩ := step (3 + Sp mid last (i - 1)) (by omega) hlt
      rw [hp', (ht (tags_private (by omega) hb)).2.1, colS i hi1]
  refine ⟨col, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [col0]; exact hf0x
  · rw [col0]; have := (step 1 le_rfl (by omega)).1; rw [hs1] at this; exact this
  · rw [col0, ← hσ2]; exact (step 2 (by omega) (by omega)).1
  · intro i hi1 hi2 q hq1 hq2
    have hb := hspi i hi1 hi2
    have hsl : Sp mid last (i - 1) < Sp mid last i := by
      have := Sp_lt (mid := mid) (last := last) (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this
    rcases Nat.lt_or_ge q (3 + Sp mid last (i - 1)) with hq | hq
    · -- left corner
      have hq' : q = 2 + Sp mid last (i - 1) := by omega
      have hqR : q < R := by omega
      obtain ⟨-, -, -, -, -, hc⟩ := step q (by omega) hqR
      have hc := hc (by rw [hq']; exact tags_corner (by omega))
      rw [colS i hi1, show 3 + Sp mid last (i - 1) = q + 1 by omega, fw, if_neg (by omega)]
      exact hc.2.2.2
    · rcases Nat.lt_or_ge q R with hqR | hqR
      · have := (step q (by omega) hqR).1
        rw [key i hi1 hi2 q hq hq2] at this
        rw [fw, if_neg (by omega)]; exact this
      · have hqe : q = R := by omega
        have hk := key i hi1 hi2 q hq hq2
        rw [hqe] at hk
        rw [hqe, fw, if_pos rfl, ← hk, ← (inv R (by omega) le_rfl).2.2]
        exact hacc.1
  · intro i hi
    have hc0 : 2 + Sp mid last i < R := by
      have := Sp_lt (mid := mid) (last := last) i (by omega)
      have := hspi (i + 1) (by omega) hi; omega
    obtain ⟨-, -, -, -, -, hc⟩ := step (2 + Sp mid last i) (by omega) hc0
    have hc := hc (tags_corner (by omega))
    have e1 : col (i + 1) = (σ (2 + Sp mid last i + 1)).f := by
      rw [colS (i + 1) (by omega)]; congr 2; simp; omega
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hz : Sp mid last 0 = 0 := Sp_zero
      rw [hz] at hc e1
      rw [e1, col0, ← hσ2]; exact Ne.symm hc.2.2.1
    · have hsl : Sp mid last (i - 1) < Sp mid last i := by
        have := Sp_lt (mid := mid) (last := last) (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this
      rw [e1, ← key i hi0 (by omega) (2 + Sp mid last i) (by omega) le_rfl]
      exact Ne.symm hc.2.2.1
  · have hsl : Sp mid last mid.length < Sp mid last (mid.length + 1) := Sp_lt _ (by omega)
    have hk := key (mid.length + 1) (by omega) (by omega) R
      (by rw [show mid.length + 1 - 1 = mid.length by omega]; omega) (by omega)
    rw [col0, ← hk, ← (inv R (by omega) le_rfl).2.1]
    exact hacc.2
  · intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [col0]; exact Ne.symm hf0h
    · have hc0 : 2 + Sp mid last (i - 1) < R := by
        have := Sp_lt (mid := mid) (last := last) (i - 1) (by omega)
        have := hspi i hi0 hi; rw [show i - 1 + 1 = i by omega] at *; omega
      obtain ⟨-, -, -, -, -, hc⟩ := step (2 + Sp mid last (i - 1)) (by omega) hc0
      have hc := hc (tags_corner (by omega))
      rw [colS i hi0, show 3 + Sp mid last (i - 1) = 2 + Sp mid last (i - 1) + 1 by omega,
        ← (inv (2 + Sp mid last (i - 1)) (by omega) (by omega)).1]
      exact Ne.symm hc.2.1

end SymT
end FourColor

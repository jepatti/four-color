import FourColorGeometry.SymT.A9Auto
import FourColorGeometry.MW.MWSpider
import Mathlib.Data.List.GetD

/-!
# Winn's wheels `6 5 6 X` (A9): the frame and the contract words

The hub's neighbors, in the MW frame, are `C X A L`: face 0 is the hexagon `C`, then the blocks of `X`
(`true` = a hexagon, `false` = two pentagons), the block `A'` (`b`), and the lone pentagon `L` (`last`).
So `mid = faces (xb ++ [b])`, `last = false`, and the ring has `R = 2 |xb| + 5` positions.

`a9_wrun`: every proper ring coloring that is `0` on the even positions `0 … R-3` and `c1` at `R-1`
has an accepting run of the contract automaton `wstepA` / `waccA true` when `X` holds an odd number of
hexagons (the parity bit counts the tags of the `x` region).
-/

namespace FourColor
namespace SymT

open _root_.List Color MW

def a9Mid (xb : List Bool) (b : Bool) : List Bool := faces (xb ++ [b])

variable (xb : List Bool) (b : Bool)

theorem faces_append (l1 l2 : List Bool) : faces (l1 ++ l2) = faces l1 ++ faces l2 := by
  simp [faces, flatMap_append]

theorem faces_cons (b : Bool) (l : List Bool) :
    faces (b :: l) = (if b then [true] else [false, false]) ++ faces l := by
  simp [faces]

theorem faces_pk : ((faces xb).map pk).sum = 2 * xb.length := by
  induction xb with
  | nil => rfl
  | cons b l ih => rw [faces_cons]; cases b <;> simp [pk, ih] <;> ring

theorem faces_len : (faces xb).length = xb.count true + 2 * xb.count false := by
  induction xb with
  | nil => rfl
  | cons b l ih => rw [faces_cons]; cases b <;> simp [ih] <;> omega

theorem rq_a9 : rq (a9Mid xb b) false = 2 * xb.length + 4 := by
  have := faces_pk (xb ++ [b]); simp [rq, a9Mid, pk] at this ⊢; omega

theorem a9Mid_len : (a9Mid xb b).length = xb.count true + 2 * xb.count false + (if b then 1 else 2) := by
  rw [a9Mid, faces_len]; cases b <;> simp [count_append] <;> omega

theorem a9Mid_ne : a9Mid xb b ≠ [] := by cases b <;> simp [a9Mid, faces]

/-- the tags of the `X` region -/
def xtags : List Bool := xb.flatMap fun b => [false, b]

theorem flatMap_blk_faces : (faces xb).flatMap blk = xtags xb := by
  induction xb with
  | nil => rfl
  | cons b l ih => rw [faces_cons, flatMap_append, ih]; cases b <;> simp [blk, xtags]

theorem tags_a9 : tagsOf (a9Mid xb b) false = [false, true] ++ xtags xb ++ [false, b, false] := by
  have h := flatMap_blk_faces (xb ++ [b])
  simp only [tagsOf, a9Mid, flatMap_append, h]
  cases b <;> simp [xtags, blk]

theorem xtags_len : (xtags xb).length = 2 * xb.length := by
  induction xb with
  | nil => rfl
  | cons b l ih => simp [xtags] at ih ⊢; omega

theorem xtags_even : ∀ (l : List Bool) (j : ℕ), (xtags l).getD (2 * j) false = false
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | b :: l, j + 1 => by
    have := xtags_even l j
    simp only [xtags, flatMap_cons] at this ⊢
    rw [show 2 * (j + 1) = 2 * j + 2 by ring]
    simpa [getD_eq_getElem?_getD] using this

theorem xtags_count : (xtags xb).count true = xb.count true := by
  induction xb with
  | nil => rfl
  | cons b l ih => simp [xtags] at ih ⊢; cases b <;> simp [ih]

/-- tags at even positions are `false` -/
theorem tag_even {p : ℕ} (hp : p < 2 * xb.length + 5) (he : p % 2 = 0) :
    (tagsOf (a9Mid xb b) false).getD p false = false := by
  rw [tags_a9]
  rcases (show p = 0 ∨ (2 ≤ p ∧ p < 2 * xb.length + 2) ∨ p = 2 * xb.length + 2 ∨ p = 2 * xb.length + 4 by
    omega) with rfl | ⟨h1, h2⟩ | rfl | rfl
  · rfl
  · obtain ⟨j, rfl⟩ : ∃ j, p = 2 * j + 2 := ⟨(p - 2) / 2, by omega⟩
    rw [append_assoc, getD_append_right _ _ _ _ (by simp), getD_append _ _ _ _ (by simp [xtags_len]; omega)]
    simpa using xtags_even xb j
  · rw [getD_append_right _ _ _ _ (by simp [xtags_len])]; simp [xtags_len]
  · rw [getD_append_right _ _ _ _ (by simp [xtags_len])]; simp [xtags_len]

theorem tag_one : (tagsOf (a9Mid xb b) false).getD 1 false = true := by rw [tags_a9]; rfl

theorem tag_A : (tagsOf (a9Mid xb b) false).getD (2 * xb.length + 3) false = b := by
  rw [tags_a9, getD_append_right _ _ _ _ (by simp [xtags_len])]; simp [xtags_len]

theorem tags_len : (tagsOf (a9Mid xb b) false).length = 2 * xb.length + 5 := by
  rw [tags_a9]; simp [xtags_len]

theorem tags_count : ((tagsOf (a9Mid xb b) false).take (2 * xb.length + 3)).count true = 1 + xb.count true := by
  rw [tags_a9, append_assoc, take_append, take_append]
  have hl := xtags_len xb
  rw [take_of_length_le (by simp), take_of_length_le (by simp; omega)]
  simp only [length_cons, length_nil, hl]
  rw [show 2 * xb.length + 3 - 2 - 2 * xb.length = 1 by omega]
  simp [xtags_count]
  omega

/-! ### The contract run -/

/-- parity of tags before position `p` (position 1's tag included) -/
def tpar (p : ℕ) : Bool := decide (((tagsOf (a9Mid xb b) false).take p).count true % 2 = 0)

theorem tpar_succ {p : ℕ} (hp : p < 2 * xb.length + 5) :
    tpar xb b (p + 1) = xor (tpar xb b p) ((tagsOf (a9Mid xb b) false).getD p false) := by
  have hl := tags_len xb b
  have hp' : p < (tagsOf (a9Mid xb b) false).length := by omega
  unfold tpar
  rw [take_add_one, count_append, getElem?_eq_getElem hp', getD_eq_getElem?_getD, getElem?_eq_getElem hp']
  simp only [Option.toList_some, Option.getD_some]
  cases (tagsOf (a9Mid xb b) false)[p] <;> simp
  rcases Nat.mod_two_eq_zero_or_one (count true (take p (tagsOf (a9Mid xb b) false))) with h | h <;>
    simp [h, Nat.add_mod]

theorem tpar_three : tpar xb b 3 = false := by
  rw [tpar_succ xb b (by omega), tpar_succ xb b (by omega), tpar_succ xb b (by omega), tag_one,
    tag_even xb b (p := 0) (by omega) rfl, tag_even xb b (p := 2) (by omega) rfl]
  rfl

/-- the state after reading positions `0 … p-1` -/
def wsig (R : ℕ) (p : ℕ) : WS :=
  if p = 0 then .s0 else if p = 1 then .s1 else if p = 2 then .s2
  else if p = R then .e (!tpar xb b (R - 1)) else if p = R - 1 then .a (!tpar xb b (R - 1))
  else if p % 2 = 1 then .x (tpar xb b p) else .c (tpar xb b p)

/-- **The contract words are accepted.** -/
theorem a9_wrun {Q : ℕ → Color}
    (hev : ∀ p, p ≤ 2 * xb.length + 2 → p % 2 = 0 → Q p = c0)
    (hod : ∀ p, p ≤ 2 * xb.length + 3 → p % 2 = 1 → Q p ≠ c0)
    (ha : Q (2 * xb.length + 4) = c1) :
    ∀ p < 2 * xb.length + 5, wsig xb b (2 * xb.length + 5) (p + 1) ∈
      wstepA (wsig xb b (2 * xb.length + 5) p) (Q p) ((tagsOf (a9Mid xb b) false).getD p false) := by
  set R := 2 * xb.length + 5 with hR
  intro p hp
  have tE := fun q (hq : q < R) (he : q % 2 = 0) => tag_even xb b hq he
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ (3 ≤ p ∧ p + 3 ≤ R ∧ p % 2 = 1) ∨ (4 ≤ p ∧ p + 3 ≤ R ∧ p % 2 = 0) ∨
      p = R - 2 ∨ p = R - 1 by omega) with rfl | rfl | rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | rfl | rfl
  · rw [hev 0 (by omega) rfl, tE 0 (by omega) rfl]; simp [wsig, wstepA]
  · rw [tag_one]
    have : Q 1 ≠ 0 := hod 1 (by omega) rfl
    simp [wsig, wstepA, this]
  · rw [hev 2 (by omega) rfl, tE 2 (by omega) rfl]
    have h3 := tpar_three xb b
    have hs : wsig xb b R 3 = .x false := by
      simp only [wsig]; split_ifs <;> first | rfl | omega | (rw [h3])
    rw [show 2 + 1 = 3 from rfl, hs]
    simp [wsig, wstepA]
  · -- x state at an odd position
    have hq : Q p ≠ 0 := hod p (by omega) h3
    have hs : wsig xb b R p = .x (tpar xb b p) := by
      simp only [wsig]; split_ifs <;> first | rfl | omega
    have hs' : wsig xb b R (p + 1) = .c (tpar xb b (p + 1)) := by
      simp only [wsig]; split_ifs <;> first | rfl | omega
    rw [hs, hs', tpar_succ xb b (by omega)]
    simp [wstepA, hq]
  · -- c state at an even position
    have hq := hev p (by omega) h3
    have ht := tE p (by omega) h3
    have hs : wsig xb b R p = .c (tpar xb b p) := by
      simp only [wsig]; split_ifs <;> first | rfl | omega
    have hs' : wsig xb b R (p + 1) = .x (tpar xb b (p + 1)) := by
      simp only [wsig]; split_ifs <;> first | rfl | omega
    rw [hs, hs', tpar_succ xb b (by omega), ht, hq]
    simp [wstepA]
  · have hq : Q (R - 2) ≠ 0 := hod (R - 2) (by omega) (by omega)
    have ht : (tagsOf (a9Mid xb b) false).getD (R - 2) false = b := by
      rw [show R - 2 = 2 * xb.length + 3 by omega]; exact tag_A xb b
    have hs : wsig xb b R (R - 2) = .x (tpar xb b (R - 2)) := by
      simp only [wsig]; split_ifs <;> first | rfl | omega
    have hs' : wsig xb b R (R - 2 + 1) = .a (!tpar xb b (R - 1)) := by
      simp only [wsig]; split_ifs <;> first | rfl | omega
    have hp := tpar_succ xb b (p := R - 2) (by omega)
    rw [show R - 2 + 1 = R - 1 by omega, ht] at hp
    rw [hs, hs', ht, hp]
    cases tpar xb b (R - 2) <;> cases b <;> simp [wstepA, hq]
  · have ht := tE (R - 1) (by omega) (by omega)
    have hs : wsig xb b R (R - 1) = .a (!tpar xb b (R - 1)) := by
      simp only [wsig]; split_ifs <;> first | rfl | omega
    have hs' : wsig xb b R (R - 1 + 1) = .e (!tpar xb b (R - 1)) := by
      simp only [wsig]; split_ifs <;> first | rfl | omega
    rw [hs, hs', ht, show R - 1 = 2 * xb.length + 4 by omega, ha]
    simp [wstepA]

theorem a9_wacc (hpar : (xb ++ [b]).count true % 2 = 0) :
    waccA true (wsig xb b (2 * xb.length + 5) (2 * xb.length + 5)) = true := by
  have h0 : tpar xb b (2 * xb.length + 3) = decide ((1 + xb.count true) % 2 = 0) := by
    unfold tpar; rw [tags_count]
  have h1 := tpar_succ xb b (p := 2 * xb.length + 3) (by omega)
  rw [tag_A, h0] at h1
  have hs : wsig xb b (2 * xb.length + 5) (2 * xb.length + 5) = .e (!tpar xb b (2 * xb.length + 5 - 1)) := by
    simp only [wsig]; split_ifs <;> first | rfl | omega
  rw [hs, show 2 * xb.length + 5 - 1 = 2 * xb.length + 3 + 1 by omega, h1]
  rw [count_append] at hpar
  cases b <;> simp at hpar ⊢
  · have : (1 + count true xb) % 2 ≠ 0 := by omega
    simp [waccA, this]
  · have : (1 + count true xb) % 2 = 0 := by omega
    simp [waccA, this]

end SymT
end FourColor

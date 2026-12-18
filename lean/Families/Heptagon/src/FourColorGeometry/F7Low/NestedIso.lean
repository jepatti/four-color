import FourColorGeometry.Shape.N1
import FourColorGeometry.Shape.N2
import FourColorGeometry.Shape.Fin
import FourColorGeometry.Shape.IsoEmbed
import FourColorGeometry.F7Low.Nested
import FourColorGeometry.F7Low.Family

/-! # The nested program `f7G n` builds the same map as `f7Prog (n − 8)`, for every n ≥ 8

`f7G_iso j : PIso (cpmap (f7G (j + 8))) (cpmap (f7Prog j))`, a pointed isomorphism (ring order kept), and with it
`f7G_notEmbed`: non-embedding in a minimal counter-example passes from `f7Prog j` to `f7G (j + 8)`.

Ingredients (generated modules `Shape/N1`, `Shape/N2`, `Shape/Fin`; `B` is the block `[H, R 1, Y, R −1]`,
`Z = [R 3, Y, R 1, Y, R 1, H, R −3]`, rotations signed):
* `N2.piso`: `Z ++ B` and `B ++ Z` give isomorphic maps on top of any map;
* `N1.piso`: (head of `f7G`) `++ B ++ B` and (head of `f7Prog`) `++ Z` give isomorphic maps on top of any map;
* `Fin.piso`: `f7Tail` without its three outer steps is isomorphic to `R −1`, `Z` on top of the core of `f7G`.

Proof: `f7B_iso j : cpmap (f7B j) ≅ cpmap (Z ++ f7GB (j + 1))` by induction on `j` (base: `Fin` then `N2`; step:
one outer block on both sides, then `N2`), and then `N1`. The rotations by `−k` appear as numbers that depend on
the ring length, and two rotations in a row are merged, by `ecpR_add` and `ecpR_len`. -/

namespace FourColor

open Hypermap

/-- Two rotations in a row are one rotation. -/
theorem ecpR_add (M : PointedMap) (a b : ℕ) : (M.ecpR a).ecpR b = M.ecpR (a + b) := by
  obtain ⟨D, fin, dec, G, x⟩ := M
  simp only [ecpR_mk]
  congr 1
  show ((G.node⁻¹) ^ b) (((G.node⁻¹) ^ a) x) = ((G.node⁻¹) ^ (a + b)) x
  rw [add_comm, pow_add]; rfl

/-- A rotation by the ring length does nothing. -/
theorem ecpR_len (M : PointedMap) (a : ℕ) {L : ℕ} (hL : M.cpring.length = L) : M.ecpR (a + L) = M.ecpR a := by
  obtain ⟨D, fin, dec, G, x⟩ := M
  simp only [ecpR_mk]
  congr 1
  show ((G.node⁻¹) ^ (a + L)) x = ((G.node⁻¹) ^ a) x
  have h1 : L = Function.minimalPeriod (⇑(G.node⁻¹ : Equiv.Perm D)) x := by
    rw [← hL, minimalPeriod_inv]; exact length_cpring
  have h2 : ((G.node⁻¹) ^ L) x = x := by
    have h := Function.isPeriodicPt_minimalPeriod (⇑(G.node⁻¹ : Equiv.Perm D)) x
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Equiv.Perm.iterate_eq_pow] at h
    rw [h1]; exact h
  rw [pow_add, Equiv.Perm.mul_apply, h2]

/-- Equal pointed maps are isomorphic. -/
def PIso.ofEq {M M' : PointedMap} (h : M = M') : PIso M M' := h ▸ PIso.refl M

/-- A list of length `m + 4` is a head, a middle of length `m`, and three more. -/
theorem exists_ring4 {α : Type} (l : List α) (m : ℕ) (h : l.length = m + 4) :
    ∃ a0 mid b2 b1 b0, l = a0 :: (mid ++ [b2, b1, b0]) ∧ mid.length = m := by
  match l, h with
  | a0 :: t, h =>
    have ht : t.length = m + 3 := by simpa using h
    have h3 : (t.drop m).length = 3 := by rw [List.length_drop, ht]; omega
    obtain ⟨b2, b1, b0, hd⟩ := List.length_eq_three.mp h3
    refine ⟨a0, t.take m, b2, b1, b0, ?_, ?_⟩
    · rw [← hd, List.take_append_drop]
    · rw [List.length_take, ht]; omega

namespace F7Low

/-- `Z` without its last rotation, on top of `f7GB k` (ring `k + 8`). -/
def f7Zp (k : ℕ) : CProg := [.Y, .R 1, .Y, .R 1, .H, .R (k + 5)]
/-- `Z` on top of `f7GB k`. -/
def f7ZA (k : ℕ) : CProg := .R 3 :: f7Zp k
/-- The block, then `Z` (the two rotations between them merged), on top of `f7GB k`. -/
def f7ZB (k : ℕ) : CProg := [.H, .R 1, .Y, .R 2] ++ f7Zp k

theorem cprsize_f7GB (k : ℕ) : cprsize (f7GB k) = k + 8 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [f7GB, List.cons_append, List.nil_append, cprsize, ih]

theorem cprsize_f7Zp (k : ℕ) : cprsize (f7Zp k ++ f7GB k) = k + 10 := by
  simp only [f7Zp, List.cons_append, List.nil_append, cprsize, cprsize_f7GB]

/-- `N2` on top of `cpmap (f7GB j)`. -/
noncomputable def n2 (j : ℕ) : PIso (cpmap (f7ZA (j + 1) ++ f7GB (j + 1))) (cpmap (f7ZB j ++ f7GB j)) := by
  have hr := exists_ring4 (cpmap (f7GB j)).cpring (j + 4) (by rw [size_ring_cpmap, cprsize_f7GB])
  choose a0 mid b2 b1 b0 hr hm using hr
  have φ := N2.piso (cpmap (f7GB j)) hr
  rw [hm] at φ
  exact φ

/-- `N1` on top of `cpmap (f7GB (j + 1))`. -/
noncomputable def n1 (j : ℕ) : PIso (cpmap (f7G (j + 8)))
    (cpmap ([.H, .R (j + 10), .H, .R 1, .H, .R 1] ++ (f7Zp (j + 1) ++ f7GB (j + 1)))) := by
  have hr := exists_ring4 (cpmap (f7GB (j + 1))).cpring (j + 5) (by rw [size_ring_cpmap, cprsize_f7GB])
  choose a0 mid b2 b1 b0 hr hm using hr
  have φ := N1.piso (cpmap (f7GB (j + 1))) hr
  rw [hm] at φ
  exact φ

/-- The two rotations after `Z`: `R 3` then `R (j + c + 9)` is `R c` on a ring of `j + 11`. -/
theorem rot_merge (j c : ℕ) :
    cpmap (.R (j + c + 8) :: f7ZA (j + 1) ++ f7GB (j + 1)) = cpmap (.R c :: (f7Zp (j + 1) ++ f7GB (j + 1))) := by
  show ((cpmap (f7Zp (j + 1) ++ f7GB (j + 1))).ecpR 3).ecpR (j + c + 8) = (cpmap (f7Zp (j + 1) ++ f7GB (j + 1))).ecpR c
  rw [ecpR_add, show 3 + (j + c + 8) = c + (j + 1 + 10) by omega,
    ecpR_len _ c (by rw [size_ring_cpmap, cprsize_f7Zp])]

/-- The finite step: `f7Tail` is the block and `Z` on top of the core. -/
noncomputable def fin0 : PIso (cpmap f7Tail) (cpmap (f7ZB 0 ++ f7GB 0)) := by
  have e : cpmap (.R 5 :: .R 1 :: [.H, .R 1, .Y, .H, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .Y]) =
      cpmap (.R 6 :: [.H, .R 1, .Y, .H, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .Y]) := ecpR_add _ 1 5
  have φ : PIso (cpmap [.R 2, .Y, .R 8, .H, .R 8, .H, .R 1, .H, .R 8, .H, .R 8, .Y, .Y, .R 1, .Y, .Y, .Y,
      .R 1, .Y, .R 1, .Y])
      (cpmap ([.R 2, .Y, .R 1, .Y, .R 1, .H] ++
        (.R 6 :: [.H, .R 1, .Y, .H, .R 2, .Y, .H, .R 1, .Y, .R 1, .Y, .Y, .Y]))) := Fin.piso
  have ψ := (PIso.ofEq e).symm.append [.R 2, .Y, .R 1, .Y, .R 1, .H] (by simp [CpStep.IsConfig])
  exact (φ.trans ψ).append [.H, .R 1, .Y] (by simp [CpStep.IsConfig])

/-- `f7B j` is `Z` on top of `f7GB (j + 1)`. -/
noncomputable def f7B_iso : (j : ℕ) → PIso (cpmap (f7B j)) (cpmap (f7ZA (j + 1) ++ f7GB (j + 1)))
  | 0 => fin0.trans (n2 0).symm
  | j + 1 =>
    have s1 : PIso (cpmap (f7B (j + 1))) (cpmap ([.H, .R 1, .Y, .R (j + 10)] ++ (f7ZA (j + 1) ++ f7GB (j + 1)))) :=
      (f7B_iso j).append [.H, .R 1, .Y, .R (j + 10)] (by simp [CpStep.IsConfig])
    have s2 : PIso (cpmap ([.H, .R 1, .Y] ++ (.R (j + 2 + 8) :: f7ZA (j + 1) ++ f7GB (j + 1))))
        (cpmap ([.H, .R 1, .Y] ++ (.R 2 :: (f7Zp (j + 1) ++ f7GB (j + 1))))) :=
      (PIso.ofEq (rot_merge j 2)).append [.H, .R 1, .Y] (by simp [CpStep.IsConfig])
    (s1.trans s2).trans (n2 (j + 1)).symm

/-- **`f7G (j + 8)` and `f7Prog j` build the same pointed map, ring order kept.** -/
noncomputable def f7G_iso (j : ℕ) : PIso (cpmap (f7G (j + 8))) (cpmap (f7Prog j)) :=
  have s1 : PIso (cpmap (f7Prog j))
      (cpmap ([.H, .R (j + 10), .H, .R 1, .H, .R (j + 9)] ++ (f7ZA (j + 1) ++ f7GB (j + 1)))) :=
    (f7B_iso j).append [.H, .R (j + 10), .H, .R 1, .H, .R (j + 9)] (by simp [CpStep.IsConfig])
  have s2 : PIso (cpmap ([.H, .R (j + 10), .H, .R 1, .H] ++ (.R (j + 1 + 8) :: f7ZA (j + 1) ++ f7GB (j + 1))))
      (cpmap ([.H, .R (j + 10), .H, .R 1, .H] ++ (.R 1 :: (f7Zp (j + 1) ++ f7GB (j + 1))))) :=
    (PIso.ofEq (rot_merge j 1)).append [.H, .R (j + 10), .H, .R 1, .H] (by simp [CpStep.IsConfig])
  (n1 j).trans (s1.trans s2).symm

/-- **Non-embedding passes from `f7Prog j` to the nested program `f7G (j + 8)`.** -/
theorem f7G_notEmbed (j : ℕ) (H : NotEmbedP (f7Prog j)) : NotEmbedP (f7G (j + 8)) :=
  fun hmin hp => PIso.notEmbed (f7G_iso j) (fun hmin' hp' => H hmin' hp') hmin hp

/-- **The heptagon family with the nested program: every hub `n ≥ 5`**, from the even all-n step (as in
`heptagon_every_hub`) and the three low hubs of `f7G`. -/
theorem heptagon_nested (heven : ∀ V : ℕ, NotEmbedP (f7Prog (2 * V)))
    (hlow : ∀ n, 5 ≤ n → n ≤ 7 → NotEmbedP (f7G n)) (n : ℕ) (hn : 5 ≤ n) : NotEmbedP (f7G n) := by
  rcases Nat.lt_or_ge n 8 with h | h
  · exact hlow n hn (by omega)
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
    have key : NotEmbedP (f7At (j + 8)) := heptagon_every_hub heven (j + 8) (by omega)
    rw [f7At_hub (j + 8) (by omega), Nat.add_sub_cancel] at key
    intro Dm _ Gm h hmin hpre
    exact f7G_notEmbed j key hmin hpre

end F7Low

end FourColor


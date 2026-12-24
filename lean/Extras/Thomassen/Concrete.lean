import Thomassen.Final

/-!
# Checking concrete maps: orbit counts, components, planarity by tables

`orbits_eq`: a permutation has `k` cycles once a table `r : D → Fin k` is `p`-invariant, has
representatives `c`, and every dart walks down to its representative (`g` decreases along `p`).
`components_one`: every dart reaches `x0` along a parent table.  All hypotheses are decidable
on `Fin n`, so `decide` checks them.
-/

set_option linter.unusedSectionVars false

namespace FCT.Thom.Cn

open Equiv FCT FCT.Map

variable {D : Type} [Fintype D] [DecidableEq D]

theorem inv_of_sc {β : Type} {p : Perm D} (r : D → β) (hr : ∀ x, r (p x) = r x) {x y : D}
    (h : p.SameCycle x y) : r x = r y := by
  obtain ⟨m, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Perm.mul_apply, hr]; exact ih

theorem sc_rep (p : Perm D) (c : D → D) (g : D → ℕ) (hc : ∀ x, c (p x) = c x)
    (h0 : ∀ x, g x = 0 → x = c x) (hs : ∀ x, g x ≠ 0 → g (p x) < g x) :
    ∀ x, p.SameCycle x (c x) := by
  intro x
  induction hn : g x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases h : g x = 0
    · rw [← h0 x h]
    · have h1 := ih _ (hn ▸ hs x h) (p x) rfl
      rw [hc] at h1
      exact Perm.SameCycle.trans (⟨1, by simp⟩ : p.SameCycle x (p x)) h1

theorem orbits_eq (p : Perm D) (k : ℕ) (r : D → Fin k) (c : Fin k → D) (g : D → ℕ)
    (hr : ∀ x, r (p x) = r x) (hrc : ∀ i, r (c i) = i) (h0 : ∀ x, g x = 0 → x = c (r x))
    (hs : ∀ x, g x ≠ 0 → g (p x) < g x) : orbits p = k := by
  have hsc := sc_rep p (fun x => c (r x)) g (fun x => by simp only [hr]) h0 hs
  have hiff : ∀ x y, p.SameCycle x y ↔ r x = r y := fun x y =>
    ⟨inv_of_sc r hr, fun h => (hsc x).trans (by rw [h]; exact (hsc y).symm)⟩
  let F : Quotient (Perm.SameCycle.setoid p) → Fin k :=
    Quotient.lift r (fun a b h => (hiff a b).1 h)
  have hF : Function.Bijective F := by
    refine ⟨fun a b => ?_, fun i => ⟨⟦c i⟧, hrc i⟩⟩
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact fun h => Quotient.sound ((hiff _ _).2 h)
  unfold orbits
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Fintype.card_fin]

theorem components_one (M : Map D) (x0 : D) (g : D → ℕ) (par : D → D)
    (h0 : ∀ x, g x = 0 → x = x0) (hs : ∀ x, g x ≠ 0 → g (par x) < g x ∧ M.Link (par x) x) :
    M.components = 1 := by
  have hc : ∀ x, Relation.EqvGen M.Link x0 x := by
    intro x
    induction hn : g x using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      by_cases h : g x = 0
      · rw [← h0 x h]; exact Relation.EqvGen.refl _
      · exact (ih _ (hn ▸ (hs x h).1) (par x) rfl).trans _ _ _ (Relation.EqvGen.rel _ _ (hs x h).2)
  unfold components
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨⟦x0⟧⟩⟩
  induction a using Quotient.ind
  induction b using Quotient.ind
  exact Quotient.sound (((hc _).symm _ _).trans _ _ _ (hc _))

end FCT.Thom.Cn

namespace FCT.Thom.Cn

open Equiv FCT FCT.Map

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Orbit counting from a representative-picking exponent `j`: `c x = p^[j x] x` is constant on
orbits; then the orbits are counted by the fixed points of `c`. -/
theorem orbits_fix (p : Perm D) (j : D → ℕ) (hc : ∀ x, p^[j (p x)] (p x) = p^[j x] x) :
    orbits p = (Finset.univ.filter fun x => p^[j x] x = x).card := by
  classical
  let c : D → D := fun x => p^[j x] x
  have hsc : ∀ x, p.SameCycle x (c x) := fun x => ⟨j x, by
    show (p ^ (j x : ℤ)) x = p^[j x] x
    rw [zpow_natCast]; exact Perm.coe_pow p (j x) ▸ rfl⟩
  have hinv : ∀ {x y}, p.SameCycle x y → c x = c y := fun h => inv_of_sc c hc h
  have hcc : ∀ x, c (c x) = c x := fun x => (hinv (hsc x)).symm
  let F : Quotient (Perm.SameCycle.setoid p) → {x // c x = x} :=
    Quotient.lift (fun x => ⟨c x, hcc x⟩) (fun a b h => Subtype.ext (hinv h))
  have hF : Function.Bijective F := by
    refine ⟨fun a b => ?_, fun y => ⟨Quotient.mk _ y.1, Subtype.ext y.2⟩⟩
    induction a using Quotient.ind
    induction b using Quotient.ind
    intro h
    have h' : c _ = c _ := congrArg Subtype.val h
    exact Quotient.sound ((hsc _).trans (h' ▸ (hsc _).symm))
  unfold orbits
  rw [Nat.card_congr (Equiv.ofBijective F hF), Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sc_iter (p : Perm D) (j : ℕ) (x : D) : p.SameCycle x (p^[j] x) := ⟨j, by
  show (p ^ (j : ℤ)) x = p^[j] x
  rw [zpow_natCast]; exact Perm.coe_pow p j ▸ rfl⟩

/-- Darts reached from `x0` in `k` rounds of `e`, `n`, `f`. -/
def reach (M : Map D) (x0 : D) : ℕ → Finset D
  | 0 => {x0}
  | k + 1 => reach M x0 k ∪ (reach M x0 k).image M.e ∪ (reach M x0 k).image M.n ∪
      (reach M x0 k).image M.f

theorem reach_conn (M : Map D) (x0 : D) : ∀ k, ∀ x ∈ reach M x0 k, Relation.EqvGen M.Link x0 x
  | 0, x, h => by simp [reach] at h; rw [h]; exact Relation.EqvGen.refl _
  | k + 1, x, h => by
    simp only [reach, Finset.mem_union, Finset.mem_image] at h
    rcases h with ((h | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · exact reach_conn M x0 k x h
    · exact (reach_conn M x0 k y hy).trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
    · exact (reach_conn M x0 k y hy).trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
    · exact (reach_conn M x0 k y hy).trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))

theorem components_reach (M : Map D) (x0 : D) (k : ℕ) (h : ∀ x, x ∈ reach M x0 k) :
    M.components = 1 := by
  have hc : ∀ x, Relation.EqvGen M.Link x0 x := fun x => reach_conn M x0 k x (h x)
  unfold components
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => ?_⟩, ⟨⟦x0⟧⟩⟩
  induction a using Quotient.ind
  induction b using Quotient.ind
  exact Quotient.sound (((hc _).symm _ _).trans _ _ _ (hc _))

/-! ## Maps from rotation systems, computed in Lean -/

/-- Position of `i` in the rotation of `j` (degree `d`). -/
def pos (d : ℕ) (rot : ℕ → ℕ → ℕ) (j i : ℕ) : ℕ :=
  ((List.range d).find? fun k => rot j k == i).getD 0

/-- Dart `x = i*d + k` is `(i, rot i k)`; `e` reverses it. -/
def eR (N d : ℕ) (rot : ℕ → ℕ → ℕ) (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨(rot (x.1 / d) (x.1 % d) * d + pos d rot (rot (x.1 / d) (x.1 % d)) (x.1 / d)) % N,
    Nat.mod_lt _ hN⟩
/-- Next dart around the same vertex. -/
def sR (N d : ℕ) (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨(x.1 / d * d + (x.1 % d + 1) % d) % N, Nat.mod_lt _ hN⟩
/-- Previous dart around the same vertex. -/
def sRi (N d : ℕ) (hN : 0 < N) (x : Fin N) : Fin N :=
  ⟨(x.1 / d * d + (x.1 % d + d - 1) % d) % N, Nat.mod_lt _ hN⟩

/-- Smallest-index representative exponent of the orbit of `x` (`N` = number of darts). -/
def jMin {N : ℕ} (p : Fin N → Fin N) (x : Fin N) : ℕ :=
  let l := (List.range N).map fun i => (p^[i] x).1
  l.idxOf (l.foldl min N)

end FCT.Thom.Cn

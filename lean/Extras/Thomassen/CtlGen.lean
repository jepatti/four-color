import Thomassen.Trunc
set_option linter.unusedSimpArgs false

/-!
# Control maps generated in Lean from rotation systems

No stored tables: each map is built by `Cn.eR`/`Cn.sR` from its rotation system, and every count
(orbits, components) is computed by the kernel (`decide +kernel`).
* Tetrahedron (12 darts): plain, planar, bridgeless, cubic: `tet_five` (non-vacuity, cubic theorem).
* Heawood map on the torus (dual of the K7 triangulation, 42 darts): plain, bridgeless, cubic, not
  planar (Euler 44 ≠ 42), 7 pairwise adjacent faces so no coloring from {0,..,4}: Planar is needed.
* Octahedron (24 darts, all nodes degree 4): plain, planar, bridgeless, not cubic: `oc_five`.
-/

namespace FCT.Thom.Ctl

open Equiv FCT FCT.Map Cn

/-- Cubic map whose faces are the vertices of a triangulation given by its rotation (`d` = degree). -/
def cubicMap (N d : ℕ) (rot : ℕ → ℕ → ℕ) (hN : 0 < N)
    (h1 : ∀ x, eR N d rot hN (eR N d rot hN x) = x)
    (h2 : ∀ x, sRi N d hN (sR N d hN x) = x) (h3 : ∀ x, sR N d hN (sRi N d hN x) = x) :
    Map (Fin N) where
  e := ⟨eR N d rot hN, eR N d rot hN, h1, h1⟩
  n := ⟨fun x => eR N d rot hN (sRi N d hN x), fun x => sR N d hN (eR N d rot hN x),
    fun x => by simp [h1, h2, h3], fun x => by simp [h1, h2, h3]⟩
  f := ⟨sR N d hN, sRi N d hN, h2, h3⟩
  nfe := fun x => by simp [h1, h2, h3]

/-- Map whose nodes are the vertices of a graph given by its rotation. -/
def nodeMap (N d : ℕ) (rot : ℕ → ℕ → ℕ) (hN : 0 < N)
    (h1 : ∀ x, eR N d rot hN (eR N d rot hN x) = x)
    (h2 : ∀ x, sRi N d hN (sR N d hN x) = x) (h3 : ∀ x, sR N d hN (sRi N d hN x) = x) :
    Map (Fin N) where
  e := ⟨eR N d rot hN, eR N d rot hN, h1, h1⟩
  n := ⟨sR N d hN, sRi N d hN, h2, h3⟩
  f := ⟨fun x => sRi N d hN (eR N d rot hN x), fun x => eR N d rot hN (sR N d hN x),
    fun x => by simp [h1, h2, h3], fun x => by simp [h1, h2, h3]⟩
  nfe := fun x => by simp [h1, h2, h3]

def tetRot (i k : ℕ) : ℕ := ([[1, 2, 3], [0, 3, 2], [0, 1, 3], [0, 2, 1]].getD i []).getD k 0

def tet : Map (Fin 12) :=
  cubicMap 12 3 tetRot (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tet_plain : tet.Plain := by unfold Map.Plain; decide +kernel
theorem tet_cubic : ∀ z, tet.n (tet.n (tet.n z)) = z := by decide +kernel
theorem tet_cF : ∀ x, tet.f^[jMin tet.f (tet.f x)] (tet.f x) = tet.f^[jMin tet.f x] x := by
  decide +kernel
theorem tet_bridgeless : tet.Bridgeless := by
  have key : ∀ x, tet.f^[jMin tet.f x] x ≠ tet.f^[jMin tet.f (tet.e x)] (tet.e x) := by
    decide +kernel
  exact fun x h => key x (inv_of_sc (fun x => tet.f^[jMin tet.f x] x) tet_cF h)
theorem tet_planar : tet.Planar := by
  have h1 := components_reach tet 0 4 (by decide +kernel)
  have h2 := orbits_fix tet.e (jMin tet.e) (by decide +kernel)
  have h3 := orbits_fix tet.n (jMin tet.n) (by decide +kernel)
  have h4 := orbits_fix tet.f (jMin tet.f) tet_cF
  have c2 : (Finset.univ.filter fun x => tet.e^[jMin tet.e x] x = x).card = 6 := by decide +kernel
  have c3 : (Finset.univ.filter fun x => tet.n^[jMin tet.n x] x = x).card = 4 := by decide +kernel
  have c4 : (Finset.univ.filter fun x => tet.f^[jMin tet.f x] x = x).card = 4 := by decide +kernel
  unfold Map.Planar
  rw [h1, h2, h3, h4, c2, c3, c4, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Non-vacuity: the cubic theorem applies to the tetrahedron. -/
theorem tet_five (L : Fin 12 → Finset ℕ) (hLf : ∀ z, L (tet.f z) = L z)
    (hL : ∀ z, 5 ≤ (L z).card) :
    ∃ k : Fin 12 → ℕ, (∀ z, k (tet.f z) = k z) ∧ (∀ z, k (tet.e z) ≠ k z) ∧ ∀ z, k z ∈ L z :=
  five_choosable_cubic tet tet_plain tet_planar tet_bridgeless tet_cubic L hLf hL

/-! ## Heawood map on the torus -/

def hwRot (i k : ℕ) : ℕ := (i + [1, 3, 2, 6, 4, 5].getD k 0) % 7

def hw : Map (Fin 42) :=
  cubicMap 42 6 hwRot (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Face representative. -/
def hwC (x : Fin 42) : Fin 42 := hw.f^[jMin hw.f x] x

/-- The darts of a face are numbered in a row. -/
theorem hwC_eq : hwC = fun x => ⟨x.1 / 6 * 6, by omega⟩ := funext (by decide +kernel)

theorem hw_plain : hw.Plain := by unfold Map.Plain; decide +kernel
theorem hw_cubic : ∀ z, hw.n (hw.n (hw.n z)) = z := by decide +kernel
theorem hw_cF : ∀ x, hw.f^[jMin hw.f (hw.f x)] (hw.f x) = hw.f^[jMin hw.f x] x := by
  decide +kernel
theorem hw_bridgeless : hw.Bridgeless := by
  have key : ∀ x, hwC x ≠ hwC (hw.e x) := by rw [hwC_eq]; decide +kernel
  exact fun x h => key x (inv_of_sc hwC hw_cF h)
set_option maxHeartbeats 0 in
theorem hw_not_planar : ¬ hw.Planar := by
  have h1 := components_reach hw 0 5 (by decide +kernel)
  have h2 := orbits_fix hw.e (jMin hw.e) (by decide +kernel)
  have h3 := orbits_fix hw.n (jMin hw.n) (by decide +kernel)
  have h4 := orbits_fix hw.f (jMin hw.f) hw_cF
  have c2 : (Finset.univ.filter fun x => hw.e^[jMin hw.e x] x = x).card = 21 := by decide +kernel
  have c3 : (Finset.univ.filter fun x => hw.n^[jMin hw.n x] x = x).card = 14 := by decide +kernel
  have c4 : (Finset.univ.filter fun x => hw.f^[jMin hw.f x] x = x).card = 7 := by decide +kernel
  unfold Map.Planar
  rw [h1, h2, h3, h4, c2, c3, c4, Nat.card_eq_fintype_card, Fintype.card_fin]; decide

/-- The face representatives (7 faces). -/
def hwR : Finset (Fin 42) := Finset.univ.filter fun x => hwC x = x
/-- Face pairs across an edge. -/
def hwP : Finset (Fin 42 × Fin 42) := Finset.univ.image fun z => (hwC z, hwC (hw.e z))

theorem hwR_card : hwR.card = 7 := by rw [hwR, hwC_eq]; decide +kernel
theorem hw_adj : ∀ a ∈ hwR, ∀ b ∈ hwR, a ≠ b → (a, b) ∈ hwP := by rw [hwR, hwP, hwC_eq]; decide +kernel

/-- The 7 faces of the Heawood map are pairwise adjacent: no 5-coloring. -/
theorem hw_not_five : ¬ ∃ k : Fin 42 → ℕ, (∀ z, k (hw.f z) = k z) ∧ (∀ z, k (hw.e z) ≠ k z) ∧
    ∀ z, k z ∈ Finset.range 5 := by
  rintro ⟨k, hf, he, hL⟩
  have hk : ∀ x, k x = k (hwC x) := fun x => inv_of_sc k hf (Cn.sc_iter hw.f _ x)
  have hfix : ∀ a ∈ hwR, hwC a = a := fun a ha => (Finset.mem_filter.1 ha).2
  let cc : hwR → Fin 5 := fun a => ⟨k a.1, Finset.mem_range.1 (hL _)⟩
  have inj : Function.Injective cc := by
    intro a b h
    by_contra hab
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1
      (hw_adj a.1 a.2 b.1 b.2 (fun h' => hab (Subtype.ext h')))
    simp only [Prod.mk.injEq] at hz
    have e1 : k a.1 = k z := by rw [hk z, hz.1]
    have e2 : k b.1 = k (hw.e z) := by rw [hk (hw.e z), hz.2]
    exact he z (e2.symm.trans ((congrArg Fin.val h).symm.trans e1))
  have := Fintype.card_le_of_injective cc inj
  rw [Fintype.card_coe, hwR_card] at this
  simp at this

/-- Consistency: the theorem plus `hw_not_five` also give non-planarity. -/
theorem hw_not_planar' : ¬ hw.Planar := fun hP =>
  hw_not_five (five_choosable_cubic hw hw_plain hP hw_bridgeless hw_cubic _ (fun _ => rfl)
    (fun _ => by simp))

/-! ## Octahedron -/

def ocRot (i k : ℕ) : ℕ :=
  ([[1, 2, 4, 3], [0, 3, 5, 2], [0, 1, 5, 4], [0, 4, 5, 1], [0, 2, 5, 3], [1, 3, 4, 2]].getD i
    []).getD k 0

def oc : Map (Fin 24) :=
  nodeMap 24 4 ocRot (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem oc_plain : oc.Plain := by unfold Map.Plain; decide +kernel
theorem oc_not_cubic : oc.n (oc.n (oc.n 0)) ≠ 0 := by decide +kernel
theorem oc_cF : ∀ x, oc.f^[jMin oc.f (oc.f x)] (oc.f x) = oc.f^[jMin oc.f x] x := by
  decide +kernel
theorem oc_bridgeless : oc.Bridgeless := by
  have key : ∀ x, oc.f^[jMin oc.f x] x ≠ oc.f^[jMin oc.f (oc.e x)] (oc.e x) := by
    decide +kernel
  exact fun x h => key x (inv_of_sc (fun x => oc.f^[jMin oc.f x] x) oc_cF h)
theorem oc_planar : oc.Planar := by
  have h1 := components_reach oc 0 5 (by decide +kernel)
  have h2 := orbits_fix oc.e (jMin oc.e) (by decide +kernel)
  have h3 := orbits_fix oc.n (jMin oc.n) (by decide +kernel)
  have h4 := orbits_fix oc.f (jMin oc.f) oc_cF
  have c2 : (Finset.univ.filter fun x => oc.e^[jMin oc.e x] x = x).card = 12 := by decide +kernel
  have c3 : (Finset.univ.filter fun x => oc.n^[jMin oc.n x] x = x).card = 6 := by decide +kernel
  have c4 : (Finset.univ.filter fun x => oc.f^[jMin oc.f x] x = x).card = 8 := by decide +kernel
  unfold Map.Planar
  rw [h1, h2, h3, h4, c2, c3, c4, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Non-vacuity of `five_choosable_map` on a non-cubic map. -/
theorem oc_five (L : Fin 24 → Finset ℕ) (hLf : ∀ z, L (oc.f z) = L z)
    (hL : ∀ z, 5 ≤ (L z).card) :
    ∃ k : Fin 24 → ℕ, (∀ z, k (oc.f z) = k z) ∧ (∀ z, k (oc.e z) ≠ k z) ∧ ∀ z, k z ∈ L z :=
  five_choosable_map oc oc_plain oc_planar oc_bridgeless L hLf hL

end FCT.Thom.Ctl

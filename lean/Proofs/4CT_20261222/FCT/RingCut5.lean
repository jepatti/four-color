module

public import FCT.RingCut
public import FCT.Birkhoff5

@[expose] public section

/-!
# Birkhoff for rings of five faces

A ring of five distinct faces with two different whole faces on each side cannot occur in a
face-minimal counterexample (`cut_eq5` on the ring cut).
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function Relation

universe u

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D} {x : ℕ → D}

section Side

variable (hp : G.Plain) {k : ℕ} (hk2 : 2 ≤ k)
  (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
  (hF : ∀ i j, i < k → j < k → G.f.SameCycle (x i) (x j) → i = j)
  (hR : ∀ i, i < k → G.f.SameCycle (G.e (x i)) (x ((i + 1) % k)))
  (hP : G.Planar)

include hp hk2 hX hF hR hP in
/-- **Birkhoff for rings of five faces.** -/
theorem ring_birkhoff5 (hb : G.Bridgeless) (hmin : G.MinBelow) (hk5 : k = 5)
    (hin : ∃ z₁ z₂, ¬ G.f.SameCycle z₁ z₂ ∧ (∀ i, G.Inner (ringSide G x k) ((⇑G.f)^[i] z₁)) ∧
      ∀ i, G.Inner (ringSide G x k) ((⇑G.f)^[i] z₂))
    (hout : ∃ z₁ z₂, ¬ G.f.SameCycle z₁ z₂ ∧ (∀ i, G.Inner (Kc (ringSide G x k)) ((⇑G.f)^[i] z₁)) ∧
      ∀ i, G.Inner (Kc (ringSide G x k)) ((⇑G.f)^[i] z₂)) : G.FourColorable := by
  have h0 : G.CutK (ringSide G x k) (x 0) := (side_cut_iff hp hk2 hX hF hR hP _).2 ⟨0, by omega, rfl⟩
  exact cut_eq5 hp side_nclosed ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ h0 (by omega)
    (ring_hper hp hk2 hX hF hR hP) (ring_hcut hp hk2 hX hF hR hP)
    (ring_hface hp hk2 hX hF hR hP) hP hb hmin hk5 hin hout

end Side

end FCT.Map

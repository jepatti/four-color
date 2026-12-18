import FourColor.Genred.FlipChordK

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Two flips, then contract

The reducers G3, G4 delete two inner vertices and refill with a star, and the
port-level shape of the reducer is: flip TWO E-links, then contract a sparse set in the twice
flipped map.  This file is the map-level half: color the twice flipped contracted map by
minimality, and read the coloring back through both flips, keeping both chord inequalities.

* `MinimalCounterExample.ccColorable_flip2`: a contract of the twice flipped minimal
  counter-example with no contract ring has a contract coloring.
* `FlipOK.ccColoring_unflip2`: the coloring read back on `G`, four contract cases.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm
open private ccColorable_aux from FourColor.Contract

section
universe u
variable {D : Type u} [Finite D] [DecidableEq D] {G : Hypermap D} {d₁ d₂ : D}

/-- **Contracting inside the twice flipped minimal counter-example.** -/
theorem MinimalCounterExample.ccColorable_flip2 (hmin : G.MinimalCounterExample)
    (hf₁ : G.FlipOK d₁) (hab₁ : ¬ G.CFace (G.fa1 d₁) (G.fb1 d₁))
    (hf₂ : (G.flip d₁).FlipOK d₂)
    (hab₂ : ¬ (G.flip d₁).CFace ((G.flip d₁).fa1 d₂) ((G.flip d₁).fb1 d₂))
    {cc : List D} (hne1 : 1 ≤ cc.length)
    (hno : ∀ q, ¬ ((G.flip d₁).flip d₂).ContractRing cc q) :
    ((G.flip d₁).flip d₂).CcColorable cc := by
  have : Fintype D := Fintype.ofFinite D
  have hgeo : ((G.flip d₁).flip d₂).PlanarBridgelessPlainPrecubic :=
    hf₂.pbpp (hf₁.pbpp hmin.base hab₁) hab₂
  have hne : cc.length ≠ 0 := by omega
  have hif : (if cc.length = 0 then (0 : ℕ) else 1) = 1 := by simp [hne]
  refine ccColorable_aux (nG := Nat.card D) ?_ cc.length ((G.flip d₁).flip d₂) cc hgeo le_rfl ?_ hno
  · intro E _ H hgeo' hlt
    exact hmin.minimal H hgeo' hlt
  · rw [hif]; omega

end

section Apart
variable {D : Type*} [DecidableEq D] {G : Hypermap D} {d₁ d₂ : D}

/-- The six darts a flip at `d` moves. -/
def flipSupp (G : Hypermap D) (d : D) : List D :=
  [d, G.fa1 d, G.fa2 d, G.fed d, G.fb1 d, G.fb2 d]

/-- Two flips far apart: no dart moved by the one is moved by the other. -/
def FlipApart (G : Hypermap D) (d₁ d₂ : D) : Prop :=
  ∀ x ∈ G.flipSupp d₂, ∀ y ∈ G.flipSupp d₁, x ≠ y

/-- `flipSigma` fixes every dart outside the six it moves (no `FlipOK` needed). -/
theorem flipSigma_outside {x d : D} (x0 : x ≠ d) (x1 : x ≠ G.fa1 d) (x2 : x ≠ G.fa2 d)
    (x3 : x ≠ G.fed d) (x4 : x ≠ G.fb1 d) (x5 : x ≠ G.fb2 d) : G.flipSigma d x = x := by
  simp [flipSigma, swap_apply_def, x0, x1, x2, x3, x4, x5]

theorem FlipApart.fix (ha : G.FlipApart d₁ d₂) {x : D} (hx : x ∈ G.flipSupp d₂) :
    G.flipSigma d₁ x = x := by
  have h := fun y hy => ha x hx y hy
  exact flipSigma_outside (h _ (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])) (h _ (by simp [flipSupp, fa1, fa2, fed, fb1, fb2]))
    (h _ (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])) (h _ (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])) (h _ (by simp [flipSupp, fa1, fa2, fed, fb1, fb2]))
    (h _ (by simp [flipSupp, fa1, fa2, fed, fb1, fb2]))

theorem FlipApart.node (ha : G.FlipApart d₁ d₂) {x : D} (hx : x ∈ G.flipSupp d₂) :
    (G.flip d₁).node x = G.node x := by
  rw [flip_node_apply, ha.fix hx]

attribute [local simp] flipSupp fa1 fa2 fed fb1 fb2

theorem FlipApart.fa1' (ha : G.FlipApart d₁ d₂) : (G.flip d₁).fa1 d₂ = G.fa1 d₂ :=
  ha.node (by simp)

theorem FlipApart.fed' : (G.flip d₁).fed d₂ = G.fed d₂ := rfl

theorem FlipApart.fa2' (ha : G.FlipApart d₁ d₂) : (G.flip d₁).fa2 d₂ = G.fa2 d₂ := by
  show (G.flip d₁).node ((G.flip d₁).node d₂) = G.node (G.node d₂)
  rw [show (G.flip d₁).node d₂ = G.node d₂ from ha.fa1', ha.node (x := G.node d₂) (by simp)]

theorem FlipApart.fb1' (ha : G.FlipApart d₁ d₂) : (G.flip d₁).fb1 d₂ = G.fb1 d₂ := by
  show (G.flip d₁).node ((G.flip d₁).edge d₂) = G.node (G.edge d₂)
  rw [flip_edge, ha.node (x := G.edge d₂) (by simp)]

theorem FlipApart.fb2' (ha : G.FlipApart d₁ d₂) : (G.flip d₁).fb2 d₂ = G.fb2 d₂ := by
  show (G.flip d₁).node ((G.flip d₁).node ((G.flip d₁).edge d₂)) = G.node (G.node (G.edge d₂))
  rw [flip_edge, ha.node (x := G.edge d₂) (by simp),
    ha.node (x := G.node (G.edge d₂)) (by simp)]

/-- **A flip far from a flip stays legal.** -/
theorem FlipApart.flipOK (ha : G.FlipApart d₁ d₂) (hf : G.FlipOK d₂) :
    (G.flip d₁).FlipOK d₂ := by
  have ea : (G.flip d₁).fa1 d₂ = G.fa1 d₂ := ha.fa1'
  have eb : (G.flip d₁).fa2 d₂ = G.fa2 d₂ := ha.fa2'
  have ec : (G.flip d₁).fed d₂ = G.fed d₂ := rfl
  have ed : (G.flip d₁).fb1 d₂ = G.fb1 d₂ := ha.fb1'
  have ee : (G.flip d₁).fb2 d₂ = G.fb2 d₂ := ha.fb2'
  obtain ⟨n1, n2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hf
  exact
    { n1 := by rw [eb, ha.node (x := G.fa2 d₂) (by simp)]; exact n1
      n2 := by rw [ee, ha.node (x := G.fb2 d₂) (by simp), ec]; exact n2
      h1 := by rw [ea]; exact h1
      h2 := by rw [eb]; exact h2
      h3 := by rw [ec]; exact h3
      h4 := by rw [ed]; exact h4
      h5 := by rw [ee]; exact h5
      h6 := by rw [ea, eb]; exact h6
      h7 := by rw [ea, ec]; exact h7
      h8 := by rw [ea, ed]; exact h8
      h9 := by rw [ea, ee]; exact h9
      h10 := by rw [eb, ec]; exact h10
      h11 := by rw [eb, ed]; exact h11
      h12 := by rw [eb, ee]; exact h12
      h13 := by rw [ec, ed]; exact h13
      h14 := by rw [ec, ee]; exact h14
      h15 := by rw [ed, ee]; exact h15 }

/-- Both ends of the second flip are off the first flipped E-link. -/
theorem FlipApart.ne_d₁ (ha : G.FlipApart d₁ d₂) {x : D} (hx : x ∈ G.flipSupp d₂) :
    x ≠ d₁ ∧ x ≠ G.fed d₁ := ⟨ha x hx d₁ (by simp), ha x hx (G.fed d₁) (by simp)⟩

end Apart

section Unflip2
variable {D : Type*} [Finite D] [DecidableEq D] {G : Hypermap D} {d₁ d₂ : D}

/-- **The second flip separates the same two faces in `G`.** -/
theorem FlipApart.cface_iff (ha : G.FlipApart d₁ d₂) (hf₁ : G.FlipOK d₁) (hp : G.Plain) :
    (G.flip d₁).CFace ((G.flip d₁).fa1 d₂) ((G.flip d₁).fb1 d₂) ↔
      G.CFace (G.fa1 d₂) (G.fb1 d₂) := by
  haveI : Fintype D := Fintype.ofFinite D
  rw [ha.fa1', ha.fb1']
  obtain ⟨x0, x3⟩ := ha.ne_d₁ (x := G.fa1 d₂) (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
  obtain ⟨y0, y3⟩ := ha.ne_d₁ (x := G.fb1 d₂) (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
  exact hf₁.cface_iff hp x0 x3 y0 y3

/-- **Reading a coloring of the twice flipped map back on `G`.**  Four contract cases, with
both chord inequalities. -/
theorem FlipApart.ccColoring_unflip2 (ha : G.FlipApart d₁ d₂) (hf₁ : G.FlipOK d₁)
    (hf₂ : G.FlipOK d₂) (hp : G.Plain) {cc : List D} {k : D → Color}
    (hk : ((G.flip d₁).flip d₂).CcColoring cc k)
    (hd₁ : d₁ ∉ G.insertE (d₂ :: cc)) (hd₂ : d₂ ∉ G.insertE cc) :
    ∃ k' : D → Color,
      (G.CcColoring cc k' ∨ G.CcColoring (d₁ :: cc) k' ∨ G.CcColoring (d₂ :: cc) k' ∨
        G.CcColoring (d₁ :: d₂ :: cc) k') ∧
      k' (G.fa1 d₁) ≠ k' (G.fb1 d₁) ∧ k' (G.fa1 d₂) ≠ k' (G.fb1 d₂) := by
  have hf₂' : (G.flip d₁).FlipOK d₂ := ha.flipOK hf₂
  have hp₁ : (G.flip d₁).Plain := flip_plain _ _ hp
  have hd₂' : d₂ ∉ (G.flip d₁).insertE cc := by rwa [insertE_flip]
  obtain ⟨hcase, hne₂⟩ := hf₂'.ccColoring_unflip_chord hp₁ hk hd₂'
  set k₁ := unflipCol (G.flip d₁) d₂ k with hk₁
  -- the first inequality, moved to `G`'s own apexes
  rw [ha.fa1', ha.fb1'] at hne₂
  have hmove : ∀ x ∈ G.flipSupp d₂, unflipCol G d₁ k₁ x = k₁ x := by
    intro x hx
    obtain ⟨x0, x3⟩ := ha.ne_d₁ hx
    exact unflipCol_other k₁ x0 x3
  have hA : unflipCol G d₁ k₁ (G.fa1 d₂) = k₁ (G.fa1 d₂) := hmove _ (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
  have hB : unflipCol G d₁ k₁ (G.fb1 d₂) = k₁ (G.fb1 d₂) := hmove _ (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
  rcases hcase with hc | hc
  · -- inner case: contract `d₂ :: cc` in `G.flip d₁`
    have hc' : (G.flip d₁).CcColoring (d₂ :: cc) k₁ := hc
    obtain ⟨hcase', hne₁⟩ := hf₁.ccColoring_unflip_chord hp hc' hd₁
    refine ⟨unflipCol G d₁ k₁, ?_, hne₁, by rw [hA, hB]; exact hne₂⟩
    rcases hcase' with h | h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  · -- inner case: contract `cc` in `G.flip d₁`
    have hd₁' : d₁ ∉ G.insertE cc := fun hm => hd₁ (by
      rw [insertE_cons]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    obtain ⟨hcase', hne₁⟩ := hf₁.ccColoring_unflip_chord hp hc hd₁'
    refine ⟨unflipCol G d₁ k₁, ?_, hne₁, by rw [hA, hB]; exact hne₂⟩
    rcases hcase' with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h

/-- **Coloring the twice flipped contracted map, hypotheses on `G` only.** -/
theorem MinimalCounterExample.ccColorable_flip2' (hmin : G.MinimalCounterExample)
    (ha : G.FlipApart d₁ d₂) (hf₁ : G.FlipOK d₁) (hf₂ : G.FlipOK d₂)
    (hab₁ : ¬ G.CFace (G.fa1 d₁) (G.fb1 d₁)) (hab₂ : ¬ G.CFace (G.fa1 d₂) (G.fb1 d₂))
    {cc : List D} (hne1 : 1 ≤ cc.length)
    (hno : ∀ q, ¬ ((G.flip d₁).flip d₂).ContractRing cc q) :
    ((G.flip d₁).flip d₂).CcColorable cc :=
  hmin.ccColorable_flip2 hf₁ hab₁ (ha.flipOK hf₂)
    (fun hc => hab₂ ((ha.cface_iff hf₁ hmin.plain).mp hc)) hne1 hno

end Unflip2

end Hypermap
end FourColor

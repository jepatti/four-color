import Thomassen.Concrete

/-!
# Truncation: from all maps to cubic maps

`trunc G` (darts `D ⊕ D ⊕ D`) replaces every node of `G` by a face: `inl z` is the old half-edge
`z`, `inr (inl z)`, `inr (inr z)` are the two halves of a new edge from the corner of `z` to the
corner of `n z`.  It is plain, cubic, bridgeless and planar when `G` is (Euler count by lower bounds
plus `euler_le`), the old faces survive as faces, and a face coloring of `trunc G` restricts to one
of `G`.  Hence `five_choosable_map`: Thomassen for every plain planar bridgeless map.
-/

set_option linter.unusedSectionVars false

namespace FCT.Thom

open Equiv Function FCT FCT.Map Relation

variable {D : Type} [Fintype D] [DecidableEq D]

theorem orbits_ge {β : Type} (p : Perm D) (ψ : D → β) (hinv : ∀ x, ψ (p x) = ψ x)
    (hs : Surjective ψ) : Nat.card β ≤ orbits p := by
  unfold orbits
  exact Nat.card_le_card_of_surjective (Quotient.lift ψ (fun a b h => Cn.inv_of_sc ψ hinv h))
    (fun b => let ⟨a, ha⟩ := hs b; ⟨Quotient.mk _ a, ha⟩)

namespace Tr

variable (G : Map D)

def te : D ⊕ D ⊕ D → D ⊕ D ⊕ D
  | .inl z => .inl (G.e z)
  | .inr (.inl z) => .inr (.inr (G.n z))
  | .inr (.inr z) => .inr (.inl (G.n.symm z))

def tn : D ⊕ D ⊕ D → D ⊕ D ⊕ D
  | .inl z => .inr (.inl z)
  | .inr (.inl z) => .inr (.inr z)
  | .inr (.inr z) => .inl z

def tni : D ⊕ D ⊕ D → D ⊕ D ⊕ D
  | .inl z => .inr (.inr z)
  | .inr (.inl z) => .inl z
  | .inr (.inr z) => .inr (.inl z)

def tf : D ⊕ D ⊕ D → D ⊕ D ⊕ D
  | .inl z => .inr (.inr (G.e z))
  | .inr (.inl z) => .inr (.inl (G.n z))
  | .inr (.inr z) => .inl (G.n.symm z)

def tfi : D ⊕ D ⊕ D → D ⊕ D ⊕ D
  | .inl z => .inr (.inr (G.n z))
  | .inr (.inl z) => .inr (.inl (G.n.symm z))
  | .inr (.inr z) => .inl (G.e z)

variable {G} (hp : G.Plain)
include hp

def trunc : Map (D ⊕ D ⊕ D) where
  e := ⟨te G, te G, fun x => by rcases x with z | z | z <;> simp [te, (hp z).1],
    fun x => by rcases x with z | z | z <;> simp [te, (hp z).1]⟩
  n := ⟨tn, tni, fun x => by rcases x with z | z | z <;> rfl,
    fun x => by rcases x with z | z | z <;> rfl⟩
  f := ⟨tf G, tfi G, fun x => by rcases x with z | z | z <;> simp [tf, tfi, (hp z).1],
    fun x => by rcases x with z | z | z <;> simp [tf, tfi, (hp z).1]⟩
  nfe := fun x => by rcases x with z | z | z <;> simp [te, tn, tf, (hp z).1]

theorem t_e (x) : (trunc hp).e x = te G x := rfl
theorem t_n (x) : (trunc hp).n x = tn x := rfl
theorem t_f (x) : (trunc hp).f x = tf G x := rfl

theorem f_plain (z : D) : G.f z = G.n.symm (G.e z) := by
  rw [f_eq_ne]; congr 1
  rw [Equiv.symm_apply_eq, (hp z).1]

theorem trunc_plain : (trunc hp).Plain := by
  intro x
  refine ⟨by rcases x with z | z | z <;> simp [t_e, te, (hp z).1], ?_⟩
  rcases x with z | z | z <;> simp [t_e, te, (hp z).2]

theorem trunc_cubic (x) : (trunc hp).n ((trunc hp).n ((trunc hp).n x)) = x := by
  rcases x with z | z | z <;> rfl

/-- The face label: old face, or new face of an old node. -/
def ψf (G : Map D) : D ⊕ D ⊕ D → Quotient (Perm.SameCycle.setoid G.f) ⊕
    Quotient (Perm.SameCycle.setoid G.n)
  | .inl z => .inl (Quotient.mk _ z)
  | .inr (.inl z) => .inr (Quotient.mk _ z)
  | .inr (.inr z) => .inl (Quotient.mk _ (G.n.symm z))

theorem ψf_inv (x) : ψf G ((trunc hp).f x) = ψf G x := by
  rcases x with z | z | z
  · simp only [t_f, tf, ψf]; congr 1
    exact Quotient.sound (show G.f.SameCycle _ _ from by
      rw [← f_plain hp]; exact Perm.SameCycle.symm (⟨1, by simp⟩ : G.f.SameCycle z (G.f z)))
  · simp only [t_f, tf, ψf]; congr 1
    exact Quotient.sound (show G.n.SameCycle _ _ from Perm.SameCycle.symm (⟨1, by simp⟩ : G.n.SameCycle z (G.n z)))
  · rfl

theorem trunc_bridgeless (hb : G.Bridgeless) : (trunc hp).Bridgeless := by
  intro x h
  have := Cn.inv_of_sc (ψf G) (ψf_inv hp) h
  rcases x with z | z | z
  · simp only [t_e, te, ψf, Sum.inl.injEq] at this
    exact hb z (Quotient.exact this)
  · simp [t_e, te, ψf] at this
  · simp [t_e, te, ψf] at this

theorem trunc_planar (hP : G.Planar) : (trunc hp).Planar := by
  classical
  -- edges
  have hE : Nat.card (Quotient (Perm.SameCycle.setoid G.e) ⊕ D) ≤ orbits (trunc hp).e := by
    refine orbits_ge _ (fun x => match x with
      | .inl z => .inl (Quotient.mk _ z)
      | .inr (.inl z) => .inr z
      | .inr (.inr z) => .inr (G.n.symm z)) (fun x => ?_) (fun b => ?_)
    · rcases x with z | z | z
      · simp only [t_e, te]; congr 1
        exact Quotient.sound (show G.e.SameCycle _ _ from Perm.SameCycle.symm (⟨1, by simp⟩ : G.e.SameCycle z (G.e z)))
      · simp [t_e, te]
      · rfl
    · rcases b with q | z
      · induction q using Quotient.ind with | _ z => exact ⟨.inl z, rfl⟩
      · exact ⟨.inr (.inl z), rfl⟩
  -- nodes
  have hN : Nat.card D ≤ orbits (trunc hp).n := by
    refine orbits_ge _ (fun x => match x with
      | .inl z => z
      | .inr (.inl z) => z
      | .inr (.inr z) => z) (fun x => ?_) (fun z => ⟨.inl z, rfl⟩)
    rcases x with z | z | z <;> rfl
  -- faces
  have hF : Nat.card (Quotient (Perm.SameCycle.setoid G.f) ⊕
      Quotient (Perm.SameCycle.setoid G.n)) ≤ orbits (trunc hp).f := by
    refine orbits_ge _ (ψf G) (ψf_inv hp) (fun b => ?_)
    rcases b with q | q
    · induction q using Quotient.ind with | _ z => exact ⟨.inl z, rfl⟩
    · induction q using Quotient.ind with | _ z => exact ⟨.inr (.inl z), rfl⟩
  -- components
  have hC : (trunc hp).components ≤ G.components := by
    unfold components
    have hS : Equivalence (trunc hp).Conn := EqvGen.is_equivalence _
    have L : ∀ s t, (trunc hp).Link s t → (trunc hp).Conn s t := fun s t h => EqvGen.rel _ _ h
    have h1 : ∀ z, (trunc hp).Conn (.inl z) (.inr (.inl z)) := fun z => L _ _ (Or.inr (Or.inl rfl))
    have h2 : ∀ z, (trunc hp).Conn (.inr (.inl z)) (.inr (.inr z)) :=
      fun z => L _ _ (Or.inr (Or.inl rfl))
    have step : ∀ a b, G.Link a b → (trunc hp).Conn (.inl a) (.inl b) := by
      rintro a b (rfl | rfl | rfl)
      · exact L _ _ (Or.inl rfl)
      · -- (a,0) → (a,1) → e → (n a, 2) → n → (n a, 0)
        exact hS.trans (hS.trans (h1 a) (L _ _ (Or.inl rfl))) (L _ _ (Or.inr (Or.inl rfl)))
      · have e1 : (trunc hp).Conn (.inl a) (.inr (.inr (G.e a))) := L _ _ (Or.inr (Or.inr rfl))
        have e2 : (trunc hp).Conn (.inr (.inr (G.e a))) (.inl (G.f a)) := by
          have := L (.inr (.inr (G.e a))) _ (Or.inr (Or.inr rfl))
          rwa [t_f, tf, ← f_plain hp] at this
        exact hS.trans e1 e2
    apply Nat.card_le_card_of_surjective
      (Quotient.map (sa := ⟨EqvGen G.Link, EqvGen.is_equivalence _⟩)
        (sb := ⟨EqvGen (trunc hp).Link, EqvGen.is_equivalence _⟩) Sum.inl
        (fun a b hab => by
          induction hab with
          | rel x y h => exact step x y h
          | refl => exact hS.refl _
          | symm _ _ _ ih => exact hS.symm ih
          | trans _ _ _ _ _ ih1 ih2 => exact hS.trans ih1 ih2))
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      rcases x with z | z | z
      · exact ⟨Quotient.mk _ z, rfl⟩
      · exact ⟨Quotient.mk _ z, Quotient.sound (h1 z)⟩
      · exact ⟨Quotient.mk _ z, Quotient.sound (hS.trans (h1 z) (h2 z))⟩
  have hEu := (trunc hp).euler_le
  have c1 : Nat.card (D ⊕ D ⊕ D) = Nat.card D + (Nat.card D + Nat.card D) := by
    rw [Nat.card_sum, Nat.card_sum]
  rw [Nat.card_sum] at hE hF
  unfold Planar at hP ⊢
  rw [c1] at hEu ⊢
  unfold orbits at hP hE hF hN hEu ⊢
  omega

end Tr

open Tr in
/-- **Thomassen (1994), for maps**: every plain planar bridgeless map is 5-face-choosable. -/
theorem five_choosable_map (M : Map D) (hp : M.Plain) (hP : M.Planar) (hb : M.Bridgeless)
    (L : D → Finset ℕ) (hLf : ∀ z, L (M.f z) = L z) (hL : ∀ z, 5 ≤ (L z).card) :
    ∃ k : D → ℕ, (∀ z, k (M.f z) = k z) ∧ (∀ z, k (M.e z) ≠ k z) ∧ ∀ z, k z ∈ L z := by
  classical
  let L' : D ⊕ D ⊕ D → Finset ℕ := fun x => match x with
    | .inl z => L z
    | .inr (.inl _) => Finset.range 5
    | .inr (.inr z) => L (M.n.symm z)
  have hLf' : ∀ x, L' ((trunc hp).f x) = L' x := by
    rintro (z | z | z)
    · show L (M.n.symm (M.e z)) = L z
      rw [← f_plain hp, hLf]
    · rfl
    · rfl
  have hL' : ∀ x, 5 ≤ (L' x).card := by
    rintro (z | z | z)
    · exact hL z
    · simp [L']
    · exact hL _
  obtain ⟨k, hkf, hke, hkL⟩ := five_choosable_cubic (trunc hp) (trunc_plain hp)
    (trunc_planar hp hP) (trunc_bridgeless hp hb) (trunc_cubic hp) L' hLf' hL'
  refine ⟨fun z => k (.inl z), fun z => ?_, fun z => hke (.inl z), fun z => hkL (.inl z)⟩
  have h2 : (trunc hp).f ((trunc hp).f (.inl z)) = .inl (M.f z) := by
    simp only [t_f, tf]; rw [f_plain hp]
  show k (.inl (M.f z)) = k (.inl z)
  rw [← h2, hkf, hkf]

end FCT.Thom

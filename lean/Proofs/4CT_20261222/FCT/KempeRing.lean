module

public import FCT.Kempe

@[expose] public section

/-!
# Kempe chains seen from a ring node

Let `r` be a dart of a node of a planar plain map with a face coloring `κ`, and let the ring
darts be `r_i = n^i r` (`i < k`, `k` the node degree). The ring vector is `ρ_i = κ r_i`; the
edge of `r_i` separates the faces of `r_i` and `r_{i-1}`, so its color sum is `ρ_i ⊕ ρ_{i-1}`.

For a color sum `c`, call ring positions `i, j` *linked* (`RingLink`) when `r_i, r_j` lie in
one Kempe chain of sum `c`. This is the whole interface the reducibility checkers use:

* `ringLink_edge`: positions joined by a ring edge of sum `c` are linked;
* `ringLink_class`: linked positions have colors `ρ_i ⊕ ρ_j ∈ {0, c}`;
* `ringLink_noncross`: links do not cross (`i < j < l < m < k`, `i ~ l`, `j ~ m` give `i ~ j`);
* `ringSwitch`: for every union `S` of link classes, flipping `ρ_i ↦ ρ_i ⊕ c` on `S` is
  again the ring vector of a coloring of the same map, with the same chains.
-/

namespace FCT

open Equiv Function Relation

universe u

section Index

variable {α : Type u} [Finite α] [DecidableEq α] (σ : Perm α) (x : α)

omit [Finite α] [DecidableEq α] in
theorem iter_inj {s t : ℕ} (hs : s < minimalPeriod σ x) (ht : t < minimalPeriod σ x)
    (h : (⇑σ)^[s] x = (⇑σ)^[t] x) : s = t :=
  iterate_injOn_Iio_minimalPeriod (f := σ) (x := x) (show s ∈ Set.Iio _ from hs)
    (show t ∈ Set.Iio _ from ht) h

/-- **Index form of the cut.** On one cycle, `i < j < l < m < k`: the cut at positions
`i | l` separates positions `j` and `m`. -/
theorem sep_index {i j l m : ℕ} (hij : i < j) (hjl : j < l) (hlm : l < m)
    (hm : m < minimalPeriod σ x) :
    ¬ (σ * swap ((⇑σ)^[i] x) ((⇑σ)^[l] x)).SameCycle ((⇑σ)^[j] x) ((⇑σ)^[m] x) := by
  set k := minimalPeriod σ x
  set a := (⇑σ)^[i] x
  set b := (⇑σ)^[l] x
  set τ := σ * swap a b
  let P : α → Prop := fun z => ∃ t, i < t ∧ t ≤ l ∧ z = (⇑σ)^[t] x
  have hsucc : ∀ t, σ ((⇑σ)^[t] x) = (⇑σ)^[t + 1] x := fun t => (iterate_succ_apply' _ _ _).symm
  have hfwd : ∀ z, P z → P (τ z) := by
    rintro z ⟨t, h1, h2, rfl⟩
    rcases Nat.lt_or_ge t l with htl | htl
    · have hza : (⇑σ)^[t] x ≠ a := fun e => by have := iter_inj σ x (by omega) (by omega) e; omega
      have hzb : (⇑σ)^[t] x ≠ b := fun e => by have := iter_inj σ x (by omega) (by omega) e; omega
      refine ⟨t + 1, by omega, by omega, ?_⟩
      show σ (swap a b _) = _
      rw [swap_apply_of_ne_of_ne hza hzb, hsucc]
    · have : t = l := by omega
      subst this
      refine ⟨i + 1, by omega, by omega, ?_⟩
      show σ (swap a b b) = _
      rw [swap_apply_right, hsucc]
  have hbwd : ∀ z, ¬ P z → ¬ P (τ z) := by
    intro z hz ⟨t, h1, h2, ht⟩
    by_cases hza : z = a
    · have : τ z = (⇑σ)^[l + 1] x := by
        show σ (swap a b z) = _; rw [hza, swap_apply_left, hsucc]
      rw [this] at ht
      have := iter_inj σ x (by omega) (by omega) ht; omega
    by_cases hzb : z = b
    · exact hz ⟨l, by omega, le_rfl, hzb⟩
    have hτ : τ z = σ z := by show σ (swap a b z) = _; rw [swap_apply_of_ne_of_ne hza hzb]
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [hτ, ← hsucc] at ht
    have hz' := σ.injective ht
    rcases Nat.lt_or_ge i t' with h3 | h3
    · exact hz ⟨t', h3, by omega, hz'⟩
    · have : t' = i := by omega
      subst this; exact hza hz'
  have hR : Equivalence (fun u v : α => P u ↔ P v) := ⟨fun _ => Iff.rfl, Iff.symm, Iff.trans⟩
  have hstep : ∀ z, P z ↔ P (τ z) := fun z =>
    ⟨hfwd z, fun h => by_contra fun h' => hbwd z h' h⟩
  intro hsc
  have := (sameCycle_rec τ hR hstep hsc).1 ⟨j, hij, hjl.le, rfl⟩
  obtain ⟨t, h1, h2, ht⟩ := this
  have := iter_inj σ x hm (by omega) ht
  omega

end Index

namespace Map

variable {D : Type u} [DecidableEq D] [Finite D]

/-- The `i`-th ring dart round the node of `r`. -/
def rd (M : Map D) (r : D) (i : ℕ) : D := (⇑M.n)^[i] r

/-- Ring positions in one Kempe chain of color sum `c`. -/
def RingLink (M : Map D) (κ : D → Fin 4) (c : Fin 4) (r : D) (i j : ℕ) : Prop :=
  M.Kempe (M.CDart κ c) (M.rd r i) (M.rd r j)

omit [DecidableEq D] [Finite D] in
theorem ringLink_equiv (M : Map D) (κ : D → Fin 4) (c : Fin 4) (r : D) :
    Equivalence (M.RingLink κ c r) :=
  ⟨fun _ => (kempe_equiv _ _).refl _, fun h => (kempe_equiv _ _).symm h,
    fun h1 h2 => (kempe_equiv _ _).trans h1 h2⟩

omit [DecidableEq D] [Finite D] in
/-- `f (e x) = n⁻¹ x`: the face across the edge of `x` is the face of the previous dart. -/
theorem f_e_eq (M : Map D) (x : D) : M.f (M.e x) = M.n.symm x := by
  apply M.n.injective; rw [M.nfe]; simp

omit [DecidableEq D] [Finite D] in
/-- Positions joined by a ring edge of color sum `c` are linked. -/
theorem ringLink_edge (M : Map D) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) (r : D)
    (i : ℕ) (h : κ (M.rd r (i + 1)) ^^^ κ (M.rd r i) = c) : M.RingLink κ c r (i + 1) i := by
  set x := M.rd r (i + 1)
  have hx : M.n.symm x = M.rd r i := by
    show M.n.symm ((⇑M.n)^[i + 1] r) = _
    rw [iterate_succ_apply']; simp [rd]
  have hfe : M.f (M.e x) = M.rd r i := by rw [f_e_eq, hx]
  have hκe : κ (M.e x) = κ (M.rd r i) := by rw [← hfe, (hκ _).1]
  have l1 : M.KLink (M.CDart κ c) x (M.e x) := Or.inr ⟨by show κ x ^^^ κ (M.e x) = c; rw [hκe, h], rfl⟩
  have l2 : M.KLink (M.CDart κ c) (M.e x) (M.rd r i) := Or.inl hfe.symm
  exact EqvGen.trans _ _ _ (EqvGen.rel _ _ l1) (EqvGen.rel _ _ l2)

theorem xor_pair_trans : ∀ a b d c : Fin 4, (a ^^^ b = 0 ∨ a ^^^ b = c) →
    (b ^^^ d = 0 ∨ b ^^^ d = c) → (a ^^^ d = 0 ∨ a ^^^ d = c) := by decide

omit [DecidableEq D] [Finite D] in
/-- A Kempe chain of sum `c` uses one color pair `{α, α ⊕ c}`. -/
theorem kempe_class (M : Map D) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) {x y : D}
    (h : M.Kempe (M.CDart κ c) x y) : κ x ^^^ κ y = 0 ∨ κ x ^^^ κ y = c := by
  refine eqvGen_le (S := fun x y => κ x ^^^ κ y = 0 ∨ κ x ^^^ κ y = c)
    ⟨fun x => Or.inl (by revert x; intro x; generalize κ x = v; revert v; decide),
     fun {x y} h => by rwa [xor_comm4 (κ y)],
     fun {x y z} h1 h2 => xor_pair_trans _ _ _ _ h1 h2⟩ ?_ h
  rintro u v (rfl | ⟨hu, rfl⟩)
  · left; rw [(hκ u).1]; generalize κ u = v; revert v; decide
  · exact Or.inr hu

omit [DecidableEq D] [Finite D] in
theorem ringLink_class (M : Map D) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) (r : D)
    {i j : ℕ} (h : M.RingLink κ c r i j) :
    κ (M.rd r i) ^^^ κ (M.rd r j) = 0 ∨ κ (M.rd r i) ^^^ κ (M.rd r j) = c :=
  kempe_class M hκ c h

/-- **Ring links do not cross.** -/
theorem ringLink_noncross (M : Map D) (hM : M.Planar) (hp : M.Plain) (κ : D → Fin 4)
    (c : Fin 4) (r : D) {i j l m : ℕ} (hij : i < j) (hjl : j < l) (hlm : l < m)
    (hm : m < minimalPeriod M.n r) (h1 : M.RingLink κ c r i l) (h2 : M.RingLink κ c r j m) :
    M.RingLink κ c r i j := by
  have sc : ∀ s t, M.n.SameCycle (M.rd r s) (M.rd r t) := fun s t =>
    (sameCycle_iter M.n s r).symm.trans (sameCycle_iter M.n t r)
  exact kempe_no_cross M hM hp _ (sc i l) (sc i j) (sc i m)
    (sep_index M.n r hij hjl hlm hm) h1 h2

/-- Flip `⊕ c` on the chains through the ring positions in `S`. -/
noncomputable def ringSwitch (M : Map D) (κ : D → Fin 4) (c : Fin 4) (r : D) (S : ℕ → Prop) : D → Fin 4 := by
  classical exact switch κ c fun z => ∃ i, S i ∧ M.Kempe (M.CDart κ c) z (M.rd r i)

omit [DecidableEq D] [Finite D] in
theorem kempe_union (M : Map D) (C : D → Prop) (r : D) (S : ℕ → Prop) {u v : D} (huv : M.Kempe C u v) :
    (∃ i, S i ∧ M.Kempe C u (M.rd r i)) ↔ ∃ i, S i ∧ M.Kempe C v (M.rd r i) := by
  constructor
  · rintro ⟨i, hi, hk⟩; exact ⟨i, hi, (kempe_equiv _ _).trans ((kempe_equiv _ _).symm huv) hk⟩
  · rintro ⟨i, hi, hk⟩; exact ⟨i, hi, (kempe_equiv _ _).trans huv hk⟩

omit [DecidableEq D] [Finite D] in
/-- **Kempe switch on the ring.** It gives a coloring again, … -/
theorem ringSwitch_coloring (M : Map D) (hp : M.Plain) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) (r : D) (S : ℕ → Prop) :
    M.Coloring (M.ringSwitch κ c r S) := by
  classical exact coloring_switch M hp hκ c _ fun _ _ => kempe_union M _ r S

omit [DecidableEq D] [Finite D] in
/-- … flips a union `S` of link classes, … -/
theorem ringSwitch_rd (M : Map D) (κ : D → Fin 4) (c : Fin 4) (r : D) {S : ℕ → Prop} [DecidablePred S]
    (hS : ∀ i j, M.RingLink κ c r i j → (S i ↔ S j)) (i : ℕ) :
    M.ringSwitch κ c r S (M.rd r i) = if S i then κ (M.rd r i) ^^^ c else κ (M.rd r i) := by
  classical
  have : (∃ j, S j ∧ M.Kempe (M.CDart κ c) (M.rd r i) (M.rd r j)) ↔ S i :=
    ⟨fun ⟨j, hj, hk⟩ => (hS i j hk).2 hj, fun h => ⟨i, h, (kempe_equiv _ _).refl _⟩⟩
  unfold ringSwitch switch
  by_cases h : S i <;> simp [h, this]

theorem xor_both : ∀ a b c : Fin 4, (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by decide
theorem xor_left : ∀ a b c : Fin 4, a ≠ b → a ^^^ b ≠ c → (a ^^^ c) ^^^ b ≠ c := by decide
theorem xor_twice : ∀ a c : Fin 4, (a ^^^ c) ^^^ c = a := by decide

omit [DecidableEq D] [Finite D] in
/-- … keeps the chains, … -/
theorem ringSwitch_cdart (M : Map D) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) (r : D) (S : ℕ → Prop) :
    M.CDart (M.ringSwitch κ c r S) c = M.CDart κ c := by
  classical
  let P : D → Prop := fun z => ∃ i, S i ∧ M.Kempe (M.CDart κ c) z (M.rd r i)
  funext z
  apply propext
  change ((if P z then κ z ^^^ c else κ z) ^^^ (if P (M.e z) then κ (M.e z) ^^^ c else κ (M.e z)) = c) ↔ κ z ^^^ κ (M.e z) = c
  by_cases h : κ z ^^^ κ (M.e z) = c
  · have e : P z ↔ P (M.e z) := kempe_union M _ r S (EqvGen.rel _ _ (Or.inr ⟨h, rfl⟩))
    refine iff_of_true ?_ h
    simp only [e]
    split_ifs
    · rw [xor_both]; exact h
    · exact h
  · refine iff_of_false ?_ h
    have hne : κ z ≠ κ (M.e z) := fun e => (hκ z).2 e.symm
    split_ifs
    · rw [xor_both]; exact h
    · exact xor_left _ _ _ hne h
    · rw [xor_comm4]; exact xor_left _ _ _ hne.symm (by rwa [xor_comm4])
    · exact h

omit [DecidableEq D] [Finite D] in
/-- … and undoes itself. -/
theorem ringSwitch_twice (M : Map D) {κ : D → Fin 4} (hκ : M.Coloring κ) (c : Fin 4) (r : D) (S : ℕ → Prop) :
    M.ringSwitch (M.ringSwitch κ c r S) c r S = κ := by
  classical
  have h := M.ringSwitch_cdart hκ c r S
  funext z
  rw [ringSwitch, h]
  unfold ringSwitch switch
  split_ifs
  · exact xor_twice _ _
  · rfl

end Map

end FCT

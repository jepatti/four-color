import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.Linarith

/-!
# Thomassen's list coloring induction (1994)

Thomassen proved every planar graph is 5-choosable by a stronger statement on near-triangulations
with outer cycle `C = a b … `: if `a`, `b` are precolored with different colors, every other
outer vertex has a list of at least 3 colors and every inner vertex a list of at least 5, then
the graph can be colored from its lists.  The induction either splits along a chord or removes
the outer neighbor `w` of `a`, reserving two colors of `w`'s list for it.

`Dec Adj S a b r` is the class of finite vertex sets `S` (induced subgraphs of an ambient graph
`Adj`) with outer list `a :: b :: r` on which Thomassen's recursion runs: an edge, a chord split
into two such pieces, or the removal of an outer vertex `w` whose neighbors are `a`, one more
vertex `y`, and inner vertices.  We prove Thomassen's theorem for this class (`thomassen`) and
the 5-choosability corollary (`five_choosable`).  That every plane near-triangulation lies in the
class (the planarity part of Thomassen's proof) is not formalised here; `ThomassenCtl.lean`
places concrete triangulations in it by a checked certificate.
-/

namespace Zoo.Thomassen

variable {V : Type*} [DecidableEq V] (Adj : V → V → Prop)

inductive Dec : Finset V → V → V → List V → Prop
  | edge (a b : V) (hab : a ≠ b) : Dec {a, b} a b []
  | chord (S1 S2 : Finset V) (a b p q : V) (r r1 r2 : List V)
      (h1 : Dec S1 a b r1) (h2 : Dec S2 p q r2)
      (hpq : Adj p q) (hp : p ∈ S1) (hq : q ∈ S1)
      (hint : ∀ z ∈ S1, z ∈ S2 → z = p ∨ z = q)
      (hno : ∀ u ∈ S1, ∀ v ∈ S2, Adj u v → u ∈ S2 ∨ v ∈ S1)
      (hC1 : ∀ z ∈ r1, z ≠ a → z ≠ b → z ∈ r)
      (hC2 : ∀ z ∈ r2, z ≠ p → z ≠ q → z ∈ r ∧ z ≠ a ∧ z ≠ b)
      (hI1 : ∀ z ∈ S1, z ∉ a :: b :: r1 → z ∉ a :: b :: r)
      (hI2 : ∀ z ∈ S2, z ∉ p :: q :: r2 → z ∉ a :: b :: r) :
      Dec (S1 ∪ S2) a b r
  | remove (S' : Finset V) (a b w y : V) (r r' : List V)
      (h : Dec S' a b r')
      (hw : w ∈ r) (hwa : w ≠ a) (hwb : w ≠ b) (hwS : w ∉ S')
      (hN : ∀ z ∈ S', Adj w z → z = a ∨ z = y ∨ z ∉ a :: b :: r)
      (hC' : ∀ z ∈ r', z ∈ S')
      (hI' : ∀ z ∈ S', z ∉ a :: b :: r' → z ∉ a :: b :: r ∧ ¬ Adj w z) :
      Dec (insert w S') a b r
  /-- More outer vertices is a stronger statement: drop some from the outer list. -/
  | relax (S : Finset V) (a b : V) (r r' : List V) (h : Dec S a b r')
      (hr : ∀ z ∈ r, z ∈ a :: b :: r') (hr' : ∀ z ∈ r', z ∈ r ∨ z ∈ S) : Dec S a b r
  /-- The two precolored vertices play symmetric roles. -/
  | swap (S : Finset V) (a b : V) (r : List V) (h : Dec S a b r) : Dec S b a r
  /-- A separate inner part (another component). -/
  | disj (S1 S2 : Finset V) (a b a' b' : V) (r r2 : List V) (h1 : Dec S1 a b r)
      (h2 : Dec S2 a' b' r2) (hd : ∀ z ∈ S1, z ∉ S2) (hno : ∀ u ∈ S1, ∀ v ∈ S2, ¬ Adj u v)
      (hI : ∀ z ∈ S2, z ∉ a :: b :: r) : Dec (S1 ∪ S2) a b r

variable {Adj}

theorem Dec.mem {S : Finset V} {a b : V} {r : List V} (h : Dec Adj S a b r) : a ∈ S ∧ b ∈ S := by
  induction h with
  | edge a b _ => simp
  | chord _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 _ =>
    exact ⟨Finset.mem_union_left _ ih1.1, Finset.mem_union_left _ ih1.2⟩
  | remove _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨Finset.mem_insert_of_mem ih.1, Finset.mem_insert_of_mem ih.2⟩
  | relax _ _ _ _ _ _ _ _ ih => exact ih
  | swap _ _ _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | disj _ _ _ _ _ _ _ _ _ _ _ _ _ ih1 _ =>
    exact ⟨Finset.mem_union_left _ ih1.1, Finset.mem_union_left _ ih1.2⟩

/-- Two colors of a list of at least three, both different from `α`. -/
theorem two_colors (L : Finset ℕ) (α : ℕ) (h : 3 ≤ L.card) :
    ∃ x ∈ L, ∃ x' ∈ L, x ≠ α ∧ x' ≠ α ∧ x ≠ x' := by
  have h1 : 2 ≤ (L.erase α).card := by
    have := Finset.pred_card_le_card_erase (s := L) (a := α); omega
  obtain ⟨x, hx, x', hx', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (L.erase α).card)
  exact ⟨x, Finset.mem_of_mem_erase hx, x', Finset.mem_of_mem_erase hx',
    Finset.ne_of_mem_erase hx, Finset.ne_of_mem_erase hx', hne⟩

theorem card_erase2 (L : Finset ℕ) (x x' : ℕ) : L.card - 2 ≤ ((L.erase x).erase x').card := by
  have h1 := Finset.pred_card_le_card_erase (s := L) (a := x)
  have h2 := Finset.pred_card_le_card_erase (s := L.erase x) (a := x')
  omega

/-- **Thomassen's theorem** (1994) on the class `Dec`: precolored outer edge `a b`, outer lists of
at least 3 colors, inner lists of at least 5 colors ⇒ a coloring from the lists. -/
theorem thomassen (hsymm : ∀ u v, Adj u v → Adj v u) (hirr : ∀ v, ¬ Adj v v)
    {S : Finset V} {a b : V} {r : List V} (hD : Dec Adj S a b r) :
    ∀ (L : V → Finset ℕ) (α β : ℕ), α ≠ β →
      (∀ v ∈ r, v ≠ a → v ≠ b → 3 ≤ (L v).card) →
      (∀ v ∈ S, v ∉ a :: b :: r → 5 ≤ (L v).card) →
      ∃ c : V → ℕ, c a = α ∧ c b = β ∧ (∀ v ∈ S, v ≠ a → v ≠ b → c v ∈ L v) ∧
        ∀ u ∈ S, ∀ v ∈ S, Adj u v → c u ≠ c v := by
  induction hD with
  | edge a b hab =>
    intro L α β hαβ _ _
    refine ⟨fun v => if v = a then α else β, by simp, by simp [hab.symm], ?_, ?_⟩
    · intro v hv h1 h2; simp at hv; tauto
    · intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact absurd huv (hirr _)
      · simp [hab.symm, hαβ]
      · simp [hab.symm, hαβ.symm]
      · exact absurd huv (hirr _)
  | chord S1 S2 a b p q r r1 r2 h1 h2 hpq hp hq hint hno hC1 hC2 hI1 hI2 ih1 ih2 =>
    intro L α β hαβ h3 h5
    obtain ⟨c1, c1a, c1b, c1L, c1P⟩ := ih1 L α β hαβ
      (fun v hv h1 h2 => h3 v (hC1 v hv h1 h2) h1 h2)
      (fun v hv hn => h5 v (Finset.mem_union_left _ hv) (hI1 v hv hn))
    obtain ⟨c2, c2p, c2q, c2L, c2P⟩ := ih2 L (c1 p) (c1 q) (c1P p hp q hq hpq)
      (fun v hv h1 h2 => h3 v (hC2 v hv h1 h2).1 (hC2 v hv h1 h2).2.1 (hC2 v hv h1 h2).2.2)
      (fun v hv hn => h5 v (Finset.mem_union_right _ hv) (hI2 v hv hn))
    have ha1 := h1.mem
    have agree : ∀ v ∈ S2, (if v ∈ S1 then c1 v else c2 v) = c2 v := by
      intro v hv2
      split_ifs with hv1
      · rcases hint v hv1 hv2 with rfl | rfl
        · exact c2p.symm
        · exact c2q.symm
      · rfl
    refine ⟨fun v => if v ∈ S1 then c1 v else c2 v, by simp [ha1.1, c1a], by simp [ha1.2, c1b],
      ?_, ?_⟩
    · intro v hv hva hvb
      simp only
      split_ifs with hv1
      · exact c1L v hv1 hva hvb
      · have hv2 : v ∈ S2 := by simpa [hv1] using hv
        exact c2L v hv2 (fun h => hv1 (h ▸ hp)) (fun h => hv1 (h ▸ hq))
    · intro u hu v hv huv
      show (if u ∈ S1 then c1 u else c2 u) ≠ (if v ∈ S1 then c1 v else c2 v)
      by_cases hu1 : u ∈ S1 <;> by_cases hv1 : v ∈ S1
      · simp only [hu1, hv1, ite_true]; exact c1P u hu1 v hv1 huv
      · have hv2 : v ∈ S2 := by simpa [hv1] using hv
        rcases hno u hu1 v hv2 huv with hu2 | h
        · rw [agree u hu2, agree v hv2]; exact c2P u hu2 v hv2 huv
        · exact absurd h hv1
      · have hu2 : u ∈ S2 := by simpa [hu1] using hu
        rcases hno v hv1 u hu2 (hsymm _ _ huv) with hv2 | h
        · rw [agree u hu2, agree v hv2]; exact c2P u hu2 v hv2 huv
        · exact absurd h hu1
      · have hu2 : u ∈ S2 := by simpa [hu1] using hu
        have hv2 : v ∈ S2 := by simpa [hv1] using hv
        rw [agree u hu2, agree v hv2]; exact c2P u hu2 v hv2 huv
  | remove S' a b w y r r' h hw hwa hwb hwS hN hC' hI' ih =>
    classical
    intro L α β hαβ h3 h5
    obtain ⟨x, hx, x', hx', hxα, hx'α, hxx'⟩ := two_colors (L w) α (h3 w hw hwa hwb)
    let L' : V → Finset ℕ := fun v =>
      if Adj w v ∧ v ∉ a :: b :: r then ((L v).erase x).erase x' else L v
    obtain ⟨c', ca, cb, cL, cP⟩ := ih L' α β hαβ
      (by
        intro v hv hva hvb
        have hvS := hC' v hv
        by_cases ho : v ∈ a :: b :: r
        · have hvr : v ∈ r := by simp at ho; tauto
          simp only [L', ho, not_true_eq_false, and_false, ite_false]
          exact h3 v hvr hva hvb
        · have := h5 v (Finset.mem_insert_of_mem hvS) ho
          have := card_erase2 (L v) x x'
          simp only [L']; split_ifs <;> omega)
      (by
        intro v hv hn
        obtain ⟨ho, hadj⟩ := hI' v hv hn
        simp only [L', hadj, false_and, ite_false]
        exact h5 v (Finset.mem_insert_of_mem hv) ho)
    have hL' : ∀ v, L' v ⊆ L v := by
      intro v; simp only [L']; split_ifs
      · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      · exact le_rfl
    let cw := if c' y = x then x' else x
    have hcw : cw ∈ L w := by simp only [cw]; split_ifs <;> assumption
    have hcwy : cw ≠ c' y := by simp only [cw]; split_ifs with h <;> [exact fun e => hxx' (h ▸ e.symm); exact fun e => h e.symm]
    have hcwα : cw ≠ α := by simp only [cw]; split_ifs <;> assumption
    have hcwx : cw = x ∨ cw = x' := by simp only [cw]; split_ifs <;> simp
    have hne : ∀ v ∈ S', v ≠ w := fun v hv e => hwS (e ▸ hv)
    -- the color at `w` differs from each neighbor's
    have hw_ok : ∀ v ∈ S', Adj w v → cw ≠ c' v := by
      intro v hv hwv
      rcases hN v hv hwv with rfl | rfl | ho
      · rw [ca]; exact hcwα
      · exact hcwy
      · have hva : v ≠ a := fun e => ho (by simp [e])
        have hvb : v ≠ b := fun e => ho (by simp [e])
        have hm := cL v hv hva hvb
        simp only [L', hwv, ho, not_false_eq_true, and_self, ite_true] at hm
        intro e
        rcases hcwx with h | h
        · rw [h] at e; exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hm) e.symm
        · rw [h] at e; exact Finset.ne_of_mem_erase hm e.symm
    refine ⟨Function.update c' w cw, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne hwa.symm, ca]
    · rw [Function.update_of_ne hwb.symm, cb]
    · intro v hv hva hvb
      rcases Finset.mem_insert.mp hv with rfl | hv
      · rw [Function.update_self]; exact hcw
      · rw [Function.update_of_ne (hne v hv)]; exact hL' v (cL v hv hva hvb)
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with rfl | hu' <;> rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact absurd huv (hirr _)
      · rw [Function.update_self, Function.update_of_ne (hne v hv')]; exact hw_ok v hv' huv
      · rw [Function.update_self, Function.update_of_ne (hne u hu')]
        exact (hw_ok u hu' (hsymm _ _ huv)).symm
      · rw [Function.update_of_ne (hne u hu'), Function.update_of_ne (hne v hv')]
        exact cP u hu' v hv' huv
  | relax S a b r r' h hr hr' ih =>
    intro L α β hαβ h3 h5
    exact ih L α β hαβ
      (fun v hv hva hvb => by
        rcases hr' v hv with h | h
        · exact h3 v h hva hvb
        · by_cases ho : v ∈ a :: b :: r
          · have : v ∈ r := by simp at ho; tauto
            exact h3 v this hva hvb
          · have := h5 v h ho; omega)
      (fun v hv hn => h5 v hv (fun ho => hn (by
        simp only [List.mem_cons] at ho ⊢
        rcases ho with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · simpa using hr v h)))
  | swap S a b r h ih =>
    intro L α β hαβ h3 h5
    obtain ⟨c, ca, cb, cL, cP⟩ := ih L β α hαβ.symm (fun v hv h1 h2 => h3 v hv h2 h1)
      (fun v hv hn => h5 v hv (by simp only [List.mem_cons] at hn ⊢; tauto))
    exact ⟨c, cb, ca, fun v hv h1 h2 => cL v hv h2 h1, cP⟩

  | disj S1 S2 a b a' b' r r2 h1 h2 hd hno hI ih1 ih2 =>
    classical
    intro L α β hαβ h3 h5
    obtain ⟨c1, c1a, c1b, c1L, c1P⟩ := ih1 L α β hαβ h3
      (fun v hv hn => h5 v (Finset.mem_union_left _ hv) hn)
    have h5' : ∀ v ∈ S2, 5 ≤ (L v).card := fun v hv => h5 v (Finset.mem_union_right _ hv) (hI v hv)
    have hab2 := h2.mem
    let L' : V → Finset ℕ := fun v => if v ∈ S2 then L v else Finset.range 5
    have hL' : ∀ v, 5 ≤ (L' v).card := by
      intro v; simp only [L']; split_ifs with h
      · exact h5' v h
      · simp
    obtain ⟨α', hα'⟩ : (L a').Nonempty := Finset.card_pos.mp (by have := h5' a' hab2.1; omega)
    obtain ⟨β', hβ'⟩ : ((L b').erase α').Nonempty := Finset.card_pos.mp (by
      have := h5' b' hab2.2; have := Finset.pred_card_le_card_erase (s := L b') (a := α'); omega)
    obtain ⟨c2, c2a, c2b, c2L, c2P⟩ := ih2 L' α' β' (Finset.ne_of_mem_erase hβ').symm
      (fun v _ _ _ => by have := hL' v; omega) (fun v _ _ => hL' v)
    have c2L' : ∀ v ∈ S2, c2 v ∈ L v := by
      intro v hv
      by_cases hva : v = a'
      · subst hva; rw [c2a]; exact hα'
      by_cases hvb : v = b'
      · subst hvb; rw [c2b]; exact Finset.mem_of_mem_erase hβ'
      have := c2L v hv hva hvb; simpa [L', hv] using this
    refine ⟨fun v => if v ∈ S1 then c1 v else c2 v, by simp [h1.mem.1, c1a],
      by simp [h1.mem.2, c1b], ?_, ?_⟩
    · intro v hv hva hvb
      simp only
      split_ifs with hv1
      · exact c1L v hv1 hva hvb
      · exact c2L' v (by simpa [hv1] using hv)
    · intro u hu v hv huv
      show (if u ∈ S1 then c1 u else c2 u) ≠ (if v ∈ S1 then c1 v else c2 v)
      by_cases hu1 : u ∈ S1 <;> by_cases hv1 : v ∈ S1
      · simp only [hu1, hv1, ite_true]; exact c1P u hu1 v hv1 huv
      · exact absurd huv (hno u hu1 v (by simpa [hv1] using hv))
      · exact absurd (hsymm _ _ huv) (hno v hv1 u (by simpa [hu1] using hu))
      · simp only [hu1, hv1, ite_false]
        exact c2P u (by simpa [hu1] using hu) v (by simpa [hv1] using hv) huv

/-- **5-choosability** of every graph in the class: any lists of at least 5 colors on `S`. -/
theorem five_choosable (hsymm : ∀ u v, Adj u v → Adj v u) (hirr : ∀ v, ¬ Adj v v)
    {S : Finset V} {a b : V} {r : List V} (hD : Dec Adj S a b r) (L : V → Finset ℕ)
    (hL : ∀ v ∈ S, 5 ≤ (L v).card) :
    ∃ c : V → ℕ, (∀ v ∈ S, c v ∈ L v) ∧ ∀ u ∈ S, ∀ v ∈ S, Adj u v → c u ≠ c v := by
  classical
  have hab := hD.mem
  let L' : V → Finset ℕ := fun v => if v ∈ S then L v else Finset.range 5
  have hL' : ∀ v, 5 ≤ (L' v).card := by
    intro v; simp only [L']; split_ifs with h
    · exact hL v h
    · simp
  have eq : ∀ v ∈ S, L' v = L v := fun v hv => by simp [L', hv]
  obtain ⟨α, hα⟩ : (L a).Nonempty := Finset.card_pos.mp (by have := hL a hab.1; omega)
  obtain ⟨β, hβ⟩ : ((L b).erase α).Nonempty := Finset.card_pos.mp (by
    have := hL b hab.2; have := Finset.pred_card_le_card_erase (s := L b) (a := α); omega)
  obtain ⟨c, ca, cb, cL, cP⟩ := thomassen hsymm hirr hD L' α β (Finset.ne_of_mem_erase hβ).symm
    (fun v _ _ _ => by have := hL' v; omega) (fun v _ _ => hL' v)
  refine ⟨c, ?_, cP⟩
  intro v hv
  by_cases hva : v = a
  · subst hva; rw [ca]; exact hα
  by_cases hvb : v = b
  · subst hvb; rw [cb]; exact Finset.mem_of_mem_erase hβ
  rw [← eq v hv]; exact cL v hv hva hvb

end Zoo.Thomassen

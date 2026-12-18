import FourColorGeometry.Sym.Classes

/-!
# Language inclusion between automata, by a subset certificate; disjoint unions of automata

`InclOK A B tab`: a decidable certificate that every word accepted by `A` is accepted by `B`. Each entry `(a, S)`
pairs a state of `A` with a list `S` of states of `B`, each of which `B` can reach on the same prefix.
`UnionOK`: an automaton whose edge list is the concatenation of component automata on disjoint state ranges;
a word it accepts is accepted by one component. Together: the cover lemma for a family proof.
-/

namespace FourColor.Sym

open FourColor Color

def InclOK (A B : VA) (tab : List (ℕ × List ℕ)) : Prop :=
  (∀ a ∈ A.st, ∃ t ∈ tab, t.1 = a ∧ ∀ q ∈ t.2, q ∈ B.st) ∧
  (∀ t ∈ tab, ∀ e ∈ A.E, e.1 = t.1 → ∃ t2 ∈ tab, t2.1 = e.2.2 ∧
    ∀ q' ∈ t2.2, ∃ q ∈ t.2, (q, e.2.1, q') ∈ B.E) ∧
  (∀ t ∈ tab, t.1 ∈ A.acc → ∃ q ∈ t.2, q ∈ B.acc)

theorem incl_run {A B : VA} {tab : List (ℕ × List ℕ)} (h : InclOK A B tab) {f : ℕ} (hf : f ∈ A.acc) :
    ∀ (v : List Color) (u : List Color) (t : ℕ × List ℕ), t ∈ tab → Run A.E t.1 v f →
      (∀ q ∈ t.2, ∃ s ∈ B.st, Run B.E s u q) → ∃ s ∈ B.st, ∃ g ∈ B.acc, Run B.E s (u ++ v) g
  | [], u, t, ht, hr, hq => by
    have e : t.1 = f := hr
    obtain ⟨q, hq', hqa⟩ := h.2.2 t ht (e ▸ hf)
    obtain ⟨s, hs, hrun⟩ := hq q hq'
    exact ⟨s, hs, q, hqa, by simpa using hrun⟩
  | c :: v, u, t, ht, hr, hq => by
    obtain ⟨m, hm, hr'⟩ := hr
    obtain ⟨t2, ht2, h1, h2⟩ := h.2.1 t ht (t.1, c, m) hm rfl
    have hq2 : ∀ q' ∈ t2.2, ∃ s ∈ B.st, Run B.E s (u ++ [c]) q' := by
      intro q' hq'
      obtain ⟨q, hqS, he⟩ := h2 q' hq'
      obtain ⟨s, hs, hrun⟩ := hq q hqS
      exact ⟨s, hs, (run_append _ _ _ _).2 ⟨q, hrun, run_single.2 he⟩⟩
    have := incl_run h hf v (u ++ [c]) t2 ht2 (h1 ▸ hr') hq2
    simpa using this

/-- **Inclusion.** -/
theorem incl {A B : VA} {tab : List (ℕ × List ℕ)} (h : InclOK A B tab) {u : List Color} (hu : A.Acc u) :
    B.Acc u := by
  obtain ⟨s, hs, f, hf, hr⟩ := hu
  obtain ⟨t, ht, rfl, hS⟩ := h.1 s hs
  obtain ⟨s', hs', g, hg, hrun⟩ := incl_run h hf u [] t ht hr (fun q hq => ⟨q, hS q hq, rfl⟩)
  exact ⟨s', hs', g, hg, by simpa using hrun⟩

/-! ### Inclusion into a union of automata -/

def VA.empty : VA := ⟨[], [], []⟩

/-- like `InclOK`, with the right side a list of automata; tracked states are (component, state) pairs -/
def InclU (A : VA) (Bs : List VA) (tab : List (ℕ × List (ℕ × ℕ))) : Prop :=
  (∀ a ∈ A.st, ∃ t ∈ tab, t.1 = a ∧ ∀ q ∈ t.2, q.2 ∈ (Bs.getD q.1 VA.empty).st) ∧
  (∀ t ∈ tab, ∀ e ∈ A.E, e.1 = t.1 → ∃ t2 ∈ tab, t2.1 = e.2.2 ∧
    ∀ q' ∈ t2.2, ∃ q ∈ t.2, q.1 = q'.1 ∧ (q.2, e.2.1, q'.2) ∈ (Bs.getD q.1 VA.empty).E) ∧
  (∀ t ∈ tab, t.1 ∈ A.acc → ∃ q ∈ t.2, q.2 ∈ (Bs.getD q.1 VA.empty).acc)

theorem inclU_run {A : VA} {Bs : List VA} {tab : List (ℕ × List (ℕ × ℕ))} (h : InclU A Bs tab) {f : ℕ}
    (hf : f ∈ A.acc) : ∀ (v : List Color) (u : List Color) (t : ℕ × List (ℕ × ℕ)), t ∈ tab → Run A.E t.1 v f →
      (∀ q ∈ t.2, ∃ s ∈ (Bs.getD q.1 VA.empty).st, Run (Bs.getD q.1 VA.empty).E s u q.2) →
      ∃ i, (Bs.getD i VA.empty).Acc (u ++ v)
  | [], u, t, ht, hr, hq => by
    have e : t.1 = f := hr
    obtain ⟨q, hq', hqa⟩ := h.2.2 t ht (e ▸ hf)
    obtain ⟨s, hs, hrun⟩ := hq q hq'
    exact ⟨q.1, s, hs, q.2, hqa, by simpa using hrun⟩
  | c :: v, u, t, ht, hr, hq => by
    obtain ⟨m, hm, hr'⟩ := hr
    obtain ⟨t2, ht2, h1, h2⟩ := h.2.1 t ht (t.1, c, m) hm rfl
    have hq2 : ∀ q' ∈ t2.2, ∃ s ∈ (Bs.getD q'.1 VA.empty).st, Run (Bs.getD q'.1 VA.empty).E s (u ++ [c]) q'.2 := by
      intro q' hq'
      obtain ⟨q, hqS, hi, he⟩ := h2 q' hq'
      obtain ⟨s, hs, hrun⟩ := hq q hqS
      rw [← hi]
      exact ⟨s, hs, (run_append _ _ _ _).2 ⟨q.2, hrun, run_single.2 he⟩⟩
    have := inclU_run h hf v (u ++ [c]) t2 ht2 (h1 ▸ hr') hq2
    simpa using this

/-- **Cover by a union.** Every word accepted by `A` is accepted by some automaton of the list. -/
theorem inclU {A : VA} {Bs : List VA} {tab : List (ℕ × List (ℕ × ℕ))} (h : InclU A Bs tab) {u : List Color}
    (hu : A.Acc u) : ∃ B ∈ Bs, B.Acc u := by
  obtain ⟨s, hs, f, hf, hr⟩ := hu
  obtain ⟨t, ht, rfl, hS⟩ := h.1 s hs
  obtain ⟨i, hacc⟩ := inclU_run h hf u [] t ht hr (fun q hq => ⟨q.2, hS q hq, rfl⟩)
  simp only [List.nil_append] at hacc
  by_cases hi : i < Bs.length
  · exact ⟨Bs[i], List.getElem_mem hi, by simpa [List.getD, hi] using hacc⟩
  · exfalso
    obtain ⟨s, hs, -⟩ := hacc
    simp [List.getD, hi, VA.empty] at hs

end FourColor.Sym

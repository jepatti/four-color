import FourColorGeometry.Sym.Levels

/-!
# Disjoint sums of automata

`VA.sum [(n₀, V₀), (n₁, V₁), ...]` puts the components on consecutive state ranges (component `i` shifted by
`n₀ + ... + n_{i-1}`). If every component only uses states below its size (`boundB`), a word accepted by the sum is
accepted by one component (`sum_acc`). Used to build the landing automaton of a level ≥ 2 class: the extension
automaton plus renamed copies of the lower classes it lands in.
-/

namespace FourColor.Sym

open FourColor Color

def shiftE (k : ℕ) (E : Edges) : Edges := E.map fun e => (e.1 + k, e.2.1, e.2.2 + k)

def VA.sum : List (ℕ × VA) → VA
  | [] => VA.empty
  | (n, V) :: rest =>
    ⟨V.E ++ shiftE n (VA.sum rest).E, V.st ++ (VA.sum rest).st.map (· + n), V.acc ++ (VA.sum rest).acc.map (· + n)⟩

/-- all states of `V` are below `n` -/
def boundB (n : ℕ) (V : VA) : Bool :=
  (V.E.all fun e => Nat.blt e.1 n && Nat.blt e.2.2 n) && (V.st.all fun s => Nat.blt s n) &&
    (V.acc.all fun f => Nat.blt f n)

theorem run_low {n : ℕ} {E F : Edges} (hb : ∀ e ∈ E, e.1 < n ∧ e.2.2 < n) :
    ∀ (v : List Color) (p q : ℕ), p < n → Run (E ++ shiftE n F) p v q → Run E p v q ∧ q < n
  | [], p, q, hp, h => by
    have e : p = q := h
    subst e; exact ⟨rfl, hp⟩
  | c :: v, p, q, hp, h => by
    obtain ⟨m, hm, hr⟩ := h
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨-, hmn⟩ := hb _ hm
      obtain ⟨h1, h2⟩ := run_low hb v m q hmn hr
      exact ⟨⟨m, hm, h1⟩, h2⟩
    · obtain ⟨e, -, he⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at he
      omega

theorem run_high {n : ℕ} {E F : Edges} (hb : ∀ e ∈ E, e.1 < n ∧ e.2.2 < n) :
    ∀ (v : List Color) (p q : ℕ), n ≤ p → Run (E ++ shiftE n F) p v q → Run F (p - n) v (q - n) ∧ n ≤ q
  | [], p, q, hp, h => by
    have e : p = q := h
    subst e; exact ⟨rfl, hp⟩
  | c :: v, p, q, hp, h => by
    obtain ⟨m, hm, hr⟩ := h
    rcases List.mem_append.1 hm with hm | hm
    · have : p < n := (hb _ hm).1
      omega
    · obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
      simp only [Prod.mk.injEq] at hee
      obtain ⟨h1, h2, h3⟩ := hee
      have hmn : n ≤ m := by omega
      obtain ⟨r1, r2⟩ := run_high hb v m q hmn hr
      refine ⟨⟨m - n, ?_, r1⟩, r2⟩
      have : (p - n, c, m - n) = e := by
        rcases e with ⟨a, b, d⟩
        simp only at h1 h2 h3
        subst h2
        simp only [Prod.mk.injEq]
        exact ⟨by omega, trivial, by omega⟩
      rw [this]; exact he

theorem sum_cons_acc {n : ℕ} {V : VA} {rest : List (ℕ × VA)} (hb : boundB n V = true) {u : List Color}
    (h : (VA.sum ((n, V) :: rest)).Acc u) : V.Acc u ∨ (VA.sum rest).Acc u := by
  unfold boundB at hb
  simp only [Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hb
  obtain ⟨⟨hE, hS⟩, hA⟩ := hb
  have hE' : ∀ e ∈ V.E, e.1 < n ∧ e.2.2 < n := fun e he => hE e he
  obtain ⟨s, hs, f, hf, hr⟩ := h
  simp only [VA.sum] at hs hf hr
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨r1, r2⟩ := run_low hE' u s f (hS s hs) hr
    rcases List.mem_append.1 hf with hf | hf
    · exact Or.inl ⟨s, hs, f, hf, r1⟩
    · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf; omega
  · obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hs
    obtain ⟨r1, r2⟩ := run_high hE' u (s' + n) f (by omega) hr
    rcases List.mem_append.1 hf with hf | hf
    · have := hA f hf; omega
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
      right
      refine ⟨s', hs', a, ha, ?_⟩
      simpa using r1

/-- **A word accepted by a sum is accepted by a component.** -/
theorem sum_acc : ∀ {comps : List (ℕ × VA)}, (comps.all fun p => boundB p.1 p.2) = true →
    ∀ {u : List Color}, (VA.sum comps).Acc u → ∃ p ∈ comps, p.2.Acc u
  | [], _, u, h => by
    obtain ⟨s, hs, -⟩ := h
    simp [VA.sum, VA.empty] at hs
  | (n, V) :: rest, hb, u, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hb
    rcases sum_cons_acc hb.1 h with h | h
    · exact ⟨(n, V), List.mem_cons_self, h⟩
    · obtain ⟨p, hp, h⟩ := sum_acc hb.2 h
      exact ⟨p, List.mem_cons_of_mem _ hp, h⟩

/-- renaming keeps the state bound -/
theorem boundB_ren {n : ℕ} {V : VA} (g : EdgePerm) (h : boundB n V = true) : boundB n (V.ren g) = true := by
  unfold boundB at h ⊢
  simp only [VA.ren, renE, List.all_map, Function.comp_def] at h ⊢
  exact h

end FourColor.Sym

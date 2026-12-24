module

public import Fam.Sym.Words

@[expose] public section

/-!
# From single Kempe steps to all words

A family of traces has its own color names and a level. If one Kempe step leads from every trace of a family to a word that extends or to a
family of smaller level, then every trace of every family can be repaired (descent on the level). `InclU` compares an automaton with a
list of automata: a word that the first one reads is read by one of the others.
-/

namespace Fam.Sym

open Color

structure Family where
  /-- traces of the family, in the family's own color names -/
  T : List Color → Prop
  /-- renaming from original color names to the family's own -/
  g : Ren
  lev : ℕ

/-- a trace (original names) lies in the family -/
def Family.Has (F : Family) (et : List Color) : Prop := F.T (et.map F.g)

/-- one Kempe step per family, landing in `P` or a family of smaller level -/
def StepOK (fams : List Family) (P : List Color → Prop) : Prop :=
  ∀ F ∈ fams, ∀ et, F.T et → ∀ w, MS et w → ∃ et', MS et' w ∧
    (P (et'.map ⇑(F.g⁻¹)) ∨ ∃ F' ∈ fams, F'.lev < F.lev ∧ F'.Has (et'.map ⇑(F.g⁻¹)))

theorem map_inv_map (g : Ren) (l : List Color) : (l.map ⇑(g⁻¹)).map g = l := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id l]
  congr 1
  funext c
  simp

open Classical in
/-- **Assembly.** Every trace of every family is in the Kempe co-closure of `P`. -/
theorem coclosure_of_families (fams : List Family) (P : List Color → Prop)
    (hP : ∀ et (g : Ren), P et → P (et.map g)) (hstep : StepOK fams P) :
    ∀ et, (∃ F ∈ fams, F.Has et) → Leads P et := by
  let S : List Color → Prop := fun et => ∃ F ∈ fams, F.Has et
  have hex : ∀ et, S et → ∃ n, ∃ F ∈ fams, F.lev = n ∧ F.Has et := by
    rintro et ⟨F, hF, h⟩; exact ⟨F.lev, F, hF, rfl, h⟩
  let rank : List Color → ℕ := fun et => if h : S et then Nat.find (hex et h) else 0
  have rank_le : ∀ et F, F ∈ fams → F.Has et → rank et ≤ F.lev := by
    intro et F hF h
    have hS : S et := ⟨F, hF, h⟩
    simp only [rank, dite_eq_left_of_eq_true (eq_true hS)]
    exact Nat.find_min' (hex et hS) ⟨F, hF, rfl, h⟩
  have rank_spec : ∀ et, S et → ∃ F ∈ fams, F.lev = rank et ∧ F.Has et := by
    intro et hS
    simp only [rank, dite_eq_left_of_eq_true (eq_true hS)]
    exact Nat.find_spec (hex et hS)
  intro et hS
  refine leads_of_rank_perm (S := S) rank ?_ hS
  intro et hS
  obtain ⟨F, hF, hlev, hHas⟩ := rank_spec et hS
  refine ⟨F.g, fun w hw => ?_⟩
  obtain ⟨et', hm, hcase⟩ := hstep F hF _ hHas w hw
  refine ⟨et', hm, ?_⟩
  rcases hcase with hp | ⟨F', hF', hlt, hH'⟩
  · left
    have := hP _ F.g hp
    rwa [map_inv_map] at this
  · right
    refine ⟨(F.g)⁻¹, ⟨F', hF', hH'⟩, ?_⟩
    calc rank (et'.map ⇑(F.g⁻¹)) ≤ F'.lev := rank_le _ F' hF' hH'
      _ < F.lev := hlt
      _ = rank et := hlev

/-- **With a cover.** If every trace to reduce is good or in some family, all of them are in the co-closure. -/
theorem coclosure_of_cover (fams : List Family) (P C : List Color → Prop)
    (hP : ∀ et (g : Ren), P et → P (et.map g)) (hstep : StepOK fams P)
    (hcov : ∀ et, C et → P et ∨ ∃ F ∈ fams, F.Has et) :
    ∀ et, C et → Leads P et := by
  intro et hC
  rcases hcov et hC with hp | hf
  · intro P' _ hP'
    exact ⟨et, hp, hP'⟩
  · exact coclosure_of_families fams P hP hstep et hf

def renE (g : Ren) (E : Edges) : Edges := E.map fun e => (e.1, g e.2.1, e.2.2)

def VA.ren (g : Ren) (V : VA) : VA := ⟨renE g V.E, V.st, V.acc⟩

theorem run_ren {g : Ren} {E : Edges} : ∀ (v : List Color) (p q : ℕ),
    Run (renE g E) p (v.map g) q → Run E p v q
  | [], _, _, h => h
  | c :: v, p, q, h => by
    obtain ⟨m, hm, hr⟩ := h
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    obtain ⟨a, c', b⟩ := e
    simp only [Prod.mk.injEq] at hee
    obtain ⟨rfl, hc, rfl⟩ := hee
    have : c' = c := Ren.apply_injective g hc
    subst this
    exact ⟨b, he, run_ren v b q hr⟩

theorem acc_ren {g : Ren} {V : VA} {u : List Color} (h : (V.ren g).Acc u) : V.Acc (u.map ⇑(g⁻¹)) := by
  obtain ⟨s, hs, f, hf, hr⟩ := h
  refine ⟨s, hs, f, hf, run_ren (g := g) _ _ _ ?_⟩
  rw [map_inv_map]; exact hr

/-- traces of proper ring words of `V` (first color `c0`) -/
def WordTr (V : VA) (et : List Color) : Prop :=
  ∃ l, V.Acc (c0 :: l) ∧ Chain c0 l ∧ l.getLastD c0 ≠ c0 ∧ et = trace (c0 :: l)

/-- good traces: traces of words accepted by `V0`, up to a color permutation -/
def GoodTr (V0 : VA) (et : List Color) : Prop :=
  ∃ (g : Ren) (l : List Color), V0.Acc (c0 :: l) ∧ et = (trace (c0 :: l)).map g

theorem goodTr_map {V0 : VA} {et : List Color} (h : GoodTr V0 et) (g : Ren) : GoodTr V0 (et.map g) := by
  obtain ⟨g', l, hacc, rfl⟩ := h
  exact ⟨g * g', l, hacc, by rw [List.map_map]; congr 1; funext c; simp⟩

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

theorem chain_map (g : Ren) : ∀ (c : Color) (l : List Color), Chain c l → Chain (g c) (l.map g)
  | _, [], _ => trivial
  | _, d :: l, h => ⟨fun e => h.1 (Ren.apply_injective g e), chain_map g d l h.2⟩

theorem lastD_map (g : Ren) : ∀ (l : List Color), l.getLastD c0 ≠ c0 → (l.map g).getLastD c0 ≠ c0
  | [], h => h
  | [d], h => by
    change d ≠ c0 at h
    change g d ≠ c0
    intro e; exact h (Ren.apply_eq_zero.1 e)
  | d :: d' :: l, h => by
    have := lastD_map g (d' :: l) (by simpa [List.getLastD] using h)
    simpa [List.getLastD] using this

def allPerms : List Ren := [.same, .swap23, .swap12, .rot, .tor, .swap13]

theorem ne_of_add_ne_zero {c d : Color} (h : c + d ≠ 0) : c ≠ d := by
  rintro rfl; exact h (add_self c)

/-- a trace with no `c0` comes from a proper ring word -/
theorem proper_of_trace : ∀ (c : Color) (l : List Color), (0 : Color) ∉ steps c (l ++ [c0]) →
    Chain c l ∧ l.getLastD c ≠ c0
  | c, [], h => by
    refine ⟨trivial, fun e => h ?_⟩
    change c = c0 at e
    subst e
    simp [steps]
  | c, d :: l, h => by
    simp only [List.cons_append, steps, List.mem_cons, not_or] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hc, hl⟩ := proper_of_trace d l h2
    refine ⟨⟨ne_of_add_ne_zero (Ne.symm h1), hc⟩, ?_⟩
    cases l with
    | nil => simpa using hl
    | cons x l => simpa [List.getLastD] using hl

theorem proper_of_fills {l : List Color} {w : Shape} (h : MS (trace (c0 :: l)) w) :
    Chain c0 l ∧ l.getLastD c0 ≠ c0 := by
  have := h.zero_notMem
  rw [trace_cons] at this
  exact proper_of_trace c0 l this

structure Cls where
  Vf : VA
  h : Ren
  U : VA
  lev : ℕ

def copies (cs : List Cls) : List VA := cs.flatMap fun c => allPerms.map fun π => c.Vf.ren π

def lower (cs : List Cls) (n : ℕ) : List Cls := cs.filter fun c => decide (c.lev < n)

def famsOf (cs : List Cls) : List Family := cs.flatMap fun c => allPerms.map fun π => ⟨WordTr c.Vf, π⁻¹, c.lev⟩

theorem mem_famsOf {cs : List Cls} {c : Cls} (hc : c ∈ cs) (π : Ren) :
    (⟨WordTr c.Vf, π⁻¹, c.lev⟩ : Family) ∈ famsOf cs := by
  refine List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨π, ?_, rfl⟩⟩
  cases π <;> simp [allPerms]

theorem trace_ren_eq {u : List Color} {l' : List Color} {h : Ren} (hu : u = (c0 :: l').map ⇑(h⁻¹)) :
    trace (c0 :: l') = (trace u).map h := by
  subst hu
  rw [trace_map, List.map_map]
  conv_lhs => rw [← List.map_id (trace (c0 :: l'))]
  congr 1; funext c; simp

end Fam.Sym

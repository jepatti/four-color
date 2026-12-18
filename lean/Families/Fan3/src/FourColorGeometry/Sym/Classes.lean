import FourColorGeometry.Sym.Words
import FourColorGeometry.Sym.Assemble

/-!
# From one class's word-level step to the assembly theorem

Each coloring class is exported in its own color names (its split's skip letter becomes `c1`). Its target, the
extension automaton, is exported renamed the same way. Here: renaming an automaton, the "good" traces (words
accepted by the extension automaton, in any color names), and the `StepOK` clause of a level-1 class.
-/

namespace FourColor.Sym

open FourColor Color

def renE (g : EdgePerm) (E : Edges) : Edges := E.map fun e => (e.1, g e.2.1, e.2.2)

def VA.ren (g : EdgePerm) (V : VA) : VA := ⟨renE g V.E, V.st, V.acc⟩

theorem run_ren {g : EdgePerm} {E : Edges} : ∀ (v : List Color) (p q : ℕ),
    Run (renE g E) p (v.map g) q → Run E p v q
  | [], _, _, h => h
  | c :: v, p, q, h => by
    obtain ⟨m, hm, hr⟩ := h
    obtain ⟨e, he, hee⟩ := List.mem_map.1 hm
    obtain ⟨a, c', b⟩ := e
    simp only [Prod.mk.injEq] at hee
    obtain ⟨rfl, hc, rfl⟩ := hee
    have : c' = c := EdgePerm.apply_injective g hc
    subst this
    exact ⟨b, he, run_ren v b q hr⟩

theorem acc_ren {g : EdgePerm} {V : VA} {u : List Color} (h : (V.ren g).Acc u) : V.Acc (u.map ⇑(g⁻¹)) := by
  obtain ⟨s, hs, f, hf, hr⟩ := h
  refine ⟨s, hs, f, hf, run_ren (g := g) _ _ _ ?_⟩
  rw [map_inv_map]; exact hr

/-- traces of proper ring words of `V` (first color `c0`) -/
def WordTr (V : VA) (et : List Color) : Prop :=
  ∃ l, V.Acc (c0 :: l) ∧ Chain c0 l ∧ l.getLastD c0 ≠ c0 ∧ et = trace (c0 :: l)

/-- good traces: traces of words accepted by `V0`, up to a color permutation -/
def GoodTr (V0 : VA) (et : List Color) : Prop :=
  ∃ (g : EdgePerm) (l : List Color), V0.Acc (c0 :: l) ∧ et = (trace (c0 :: l)).map g

theorem goodTr_map {V0 : VA} {et : List Color} (h : GoodTr V0 et) (g : EdgePerm) : GoodTr V0 (et.map g) := by
  obtain ⟨g', l, hacc, rfl⟩ := h
  exact ⟨g * g', l, hacc, by rw [List.map_map]; congr 1; funext c; simp⟩

/-- the word-level step of one class, as generated (`word_step`) -/
def WordStep (Vf V0r : VA) : Prop :=
  ∀ {l : List Color}, Vf.Acc (c0 :: l) → Chain c0 l → l.getLastD c0 ≠ c0 →
    ∀ {w : Chromogram}, matchg [] (trace (c0 :: l)) w →
      ∃ l', V0r.Acc (c0 :: l') ∧ matchg [] (trace (c0 :: l')) w

/-- **Level-1 class.** Its word step into the renamed extension automaton gives the `StepOK` clause. -/
theorem step_level1 {Vf V0 : VA} {g : EdgePerm} (hs : WordStep Vf (V0.ren g)) :
    ∀ et, WordTr Vf et → ∀ w, matchg [] et w → ∃ et', matchg [] et' w ∧ GoodTr V0 (et'.map ⇑(g⁻¹)) := by
  rintro et ⟨l, hacc, hc, hl, rfl⟩ w hw
  obtain ⟨l', hacc', hm'⟩ := hs hacc hc hl hw
  refine ⟨_, hm', 1, l'.map ⇑(g⁻¹), ?_, ?_⟩
  · have := acc_ren hacc'
    simpa using this
  · rw [← trace_map]
    simp

/-- a level-1 class as a family for the assembly theorem -/
def famOf (Vf : VA) (g : EdgePerm) : Fam := ⟨WordTr Vf, g, 1⟩

theorem stepOK_level1 {V0 : VA} (cls : List (VA × EdgePerm))
    (hs : ∀ c ∈ cls, WordStep c.1 (V0.ren c.2)) :
    StepOK (cls.map fun c => famOf c.1 c.2) (GoodTr V0) := by
  intro F hF et hT w hw
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hF
  obtain ⟨et', hm, hg⟩ := step_level1 (hs c hc) et hT w hw
  exact ⟨et', hm, Or.inl hg⟩

end FourColor.Sym

import FourColorGeometry.Sym.F7OddLink
import F7Link.G0Sound
import F7Link.Compat
import FourColor.CertBase
/-!
# The odd heptagon family F7(n), every odd n >= 7, at the level of the configuration graph

Assembles the Lean-proven all-n Kempe statement `f7_coclosure` with link 2 (`g0_ext`: G0 only accepts ring words that
extend into F7(n)) and link 3 (`compat_run`, `cs_acc`: every ring coloring compatible with reducer C is, after
renaming colors, a word of `Vall`).

**Result.** For every ring coloring `w` of F7(n) (n odd, n >= 7) that a coloring of the reduced map induces
(`Compat w`), its trace is in the Kempe co-closure of the traces of ring colorings of the SAME ring length that extend
to a proper coloring of the inner vertices of F7(n) (`Ext`).

Not covered here (link 1): that reducer C is a legal reduction in a minimal counterexample (planarity and
looplessness of the identified map), and the transfer of this graph-level statement to the port's hypermap
configurations.
-/
namespace FourColor.Sym.F7Link
open FourColor Color FourColor.Sym

/-- traces of ring words of length `L` extending into the inner vertices of F7, up to a color permutation -/
def ExtTr (L : ℕ) (et : List Color) : Prop :=
  ∃ (g : EdgePerm) (w' : List Color), w'.length = L ∧ Ext w' ∧ et = (trace w').map g

theorem coclosure_mono {P Q : List Color → Prop} (hPQ : ∀ e, P e → Q e) {et : List Color}
    (h : KempeCoclosure P et) : KempeCoclosure Q et := by
  intro P' hP' hP'et
  obtain ⟨e, he, he'⟩ := h P' hP' hP'et
  exact ⟨e, hPQ e he, he'⟩

/-- the landing trace of a Kempe co-closure can be taken of the same length -/
theorem coclosure_len {P : List Color → Prop} {et : List Color} (h : KempeCoclosure P et) :
    KempeCoclosure (fun e => P e ∧ e.length = et.length) et := by
  intro P' hP' hP'et
  have hcl : KempeClosed (fun e => P' e ∧ e.length = et.length) := by
    intro e ⟨he, hl⟩
    obtain ⟨hperm, w, hw, hall⟩ := hP' e he
    refine ⟨fun g => ⟨hperm g, by simpa using hl⟩, w, hw, fun e' he' => ⟨hall e' he', ?_⟩⟩
    rw [← matchg_length _ _ _ he', matchg_length _ _ _ hw, hl]
  obtain ⟨e, hPe, hP'e, hl⟩ := h _ hcl ⟨hP'et, rfl⟩
  exact ⟨e, ⟨hPe, hl⟩, hP'e⟩

theorem chain_flat {b : Color} {tl : List Color} (htl : Chain b tl) :
    ∀ ys : List Color, (∀ y ∈ ys, y ≠ b) → Chain b ((ys.flatMap fun y => [y, b]) ++ tl)
  | [], _ => by simpa using htl
  | y :: ys, hy => by
    have h0 : y ≠ b := hy y (by simp)
    exact (show b ≠ y ∧ y ≠ b ∧ Chain b _ from ⟨h0.symm, h0, chain_flat htl ys (fun z hz => hy z (by simp [hz]))⟩)

/-- a compatible word starting with `c0` is a proper ring word, as `WordTr` needs -/
theorem compat_chain {w : List Color} (hw : Compat w) (ha : w.head? = some c0) :
    ∃ l, w = c0 :: l ∧ Chain c0 l ∧ l.getLastD c0 ≠ c0 := by
  obtain ⟨a, b, x, t1, t3, t5, ys, -, rfl, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hw
  simp only [List.cons_append, List.head?_cons, Option.some.injEq] at ha
  subst ha
  simp only [List.cons_append]
  have htl : Chain b [x, t1, x, t3, x, t5] := by
    simp only [Chain]; exact ⟨h3.symm, h4.symm, h4, h5.symm, h5, h6.symm, trivial⟩
  refine ⟨_, rfl, (show c0 ≠ b ∧ Chain b _ from ⟨h1, chain_flat htl ys h2⟩), ?_⟩
  have : (b :: ((ys.flatMap fun y => [y, b]) ++ [x, t1, x, t3, x, t5])) =
      (b :: (ys.flatMap fun y => [y, b]) ++ [x, t1, x, t3, x]) ++ [t5] := by simp
  rw [this, List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ (by simp)]; simpa using h7

/-- the canonical renaming of a compatible word, with what it does to the trace -/
theorem normalise {w : List Color} (hw : Compat w) :
    ∃ (φ : Color → Color) (g : EdgePerm), Function.Injective φ ∧ (w.map φ).head? = some c0 ∧
      (w.map φ).tail.head? = some c1 ∧ trace (w.map φ) = (trace w).map g := by
  obtain ⟨a, b, x, t1, t3, t5, ys, -, rfl, h1, -⟩ := hw
  have hab : a + b ≠ 0 := by
    intro h; apply h1; have := congrArg (a + ·) h; exact (by simpa [← add_assoc] using this : b = a).symm
  refine ⟨fun c => EdgePerm.rotTo (a + b) (a + c), EdgePerm.rotTo (a + b), ?_, by simp, ?_, ?_⟩
  · intro c d h
    have := EdgePerm.apply_injective _ h
    simpa using congrArg (a + ·) this
  · simp only [List.cons_append, List.map_cons, List.tail_cons, List.head?_cons]
    exact congrArg some (EdgePerm.rotTo_apply_self hab)
  · have : (a :: b :: (ys.flatMap fun y => [y, b]) ++ [x, t1, x, t3, x, t5]).map
        (fun c => EdgePerm.rotTo (a + b) (a + c)) =
        ((a :: b :: (ys.flatMap fun y => [y, b]) ++ [x, t1, x, t3, x, t5]).map (a + ·)).map
          (EdgePerm.rotTo (a + b)) := by rw [List.map_map]; rfl
    rw [this, trace_map, trace_map_add]

/-- a canonical compatible word gives a `WordTr Vall` trace -/
theorem wordTr_of {w : List Color} (hw : Compat w) (ha : w.head? = some c0) (hb : w.tail.head? = some c1)
    (hc : Canon false w) : WordTr F7Cover.Vall (trace w) := by
  obtain ⟨l, rfl, hl, hlast⟩ := compat_chain hw ha
  exact ⟨l, cs_acc (compat_run hw ha hb hc), hl, hlast, rfl⟩

theorem goodTr_ext {et : List Color} (h : GoodTr G0F7.V0 et) :
    ∃ (g : EdgePerm) (w' : List Color), Ext w' ∧ et = (trace w').map g := by
  obtain ⟨g, l, hacc, rfl⟩ := h
  exact ⟨g, c0 :: l, g0_ext hacc, rfl⟩

/-- **The odd heptagon family, graph level, every odd n >= 7.** Every ring coloring induced by a coloring of the
reduced map lies, by trace, in the Kempe co-closure of the ring colorings (same ring length) that extend to a
proper coloring of the inner vertices of F7(n). -/
theorem f7_odd {w : List Color} (hw : Compat w) : KempeCoclosure (ExtTr w.length) (trace w) := by
  obtain ⟨φ, g, hφ, ha, hb, htr⟩ := normalise hw
  have hw1 := compat_map hφ hw
  have key : KempeCoclosure (GoodTr G0F7.V0) (trace w) := by
    rcases canon_or (w.map φ) with hc | hc
    · have := FourColor.Sym.F7OddLink.f7_coclosure _ (wordTr_of hw1 ha hb hc)
      rw [htr] at this
      exact kempeCoclosure_of_map g this
    · have hw2 := compat_map (EdgePerm.apply_injective EdgePerm.e132) hw1
      have ha2 : ((w.map φ).map EdgePerm.e132).head? = some c0 := by
        rw [List.head?_map, ha]; rfl
      have hb2 : ((w.map φ).map EdgePerm.e132).tail.head? = some c1 := by
        have ht : ∀ (f : Color → Color) (l : List Color), (l.map f).tail = l.tail.map f := by
          intro f l; cases l <;> rfl
        rw [ht, List.head?_map, hb]; rfl
      have := FourColor.Sym.F7OddLink.f7_coclosure _ (wordTr_of hw2 ha2 hb2 hc)
      rw [trace_map, htr] at this
      exact kempeCoclosure_of_map g (kempeCoclosure_of_map EdgePerm.e132 this)
  refine coclosure_mono ?_ (coclosure_len key)
  rintro e ⟨he, hl⟩
  obtain ⟨g', w', hext, rfl⟩ := goodTr_ext he
  exact ⟨g', w', by simpa using hl, hext, rfl⟩

end FourColor.Sym.F7Link


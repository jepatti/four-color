import FourColorGeometry.Sym.CoverAll

/-!
# All levels: classes whose step lands in lower classes

A class carries its automaton `Vf`, its level, and the automaton `U` its certificate targets, renamed by `h`
(for level 1, `U` is the extension automaton). An `InclU` certificate splits `U` into the extension automaton and
renamed lower classes. With the cover of all words to reduce, every one of them is in the Kempe co-closure.
-/

namespace FourColor.Sym

open FourColor Color

theorem ne_of_add_ne_zero {c d : Color} (h : c + d ≠ 0) : c ≠ d := by
  rintro rfl; exact h (add_self c)

/-- a trace with no `c0` comes from a proper ring word -/
theorem proper_of_trace : ∀ (c : Color) (l : List Color), (0 : Color) ∉ pairmap (· + ·) c (l ++ [c0]) →
    Chain c l ∧ l.getLastD c ≠ c0
  | c, [], h => by
    refine ⟨trivial, fun e => h ?_⟩
    change c = c0 at e
    subst e
    simp [pairmap]
  | c, d :: l, h => by
    simp only [List.cons_append, pairmap, List.mem_cons, not_or] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨hc, hl⟩ := proper_of_trace d l h2
    refine ⟨⟨ne_of_add_ne_zero (Ne.symm h1), hc⟩, ?_⟩
    cases l with
    | nil => simpa using hl
    | cons x l => simpa [List.getLastD] using hl

theorem proper_of_matchg {l : List Color} {w : Chromogram} (h : matchg [] (trace (c0 :: l)) w) :
    Chain c0 l ∧ l.getLastD c0 ≠ c0 := by
  have := matchg_notMem_zero _ _ _ h
  rw [trace_cons] at this
  exact proper_of_trace c0 l this

structure Cls where
  Vf : VA
  h : EdgePerm
  U : VA
  lev : ℕ

def copies (cs : List Cls) : List VA := cs.flatMap fun c => allPerms.map fun π => c.Vf.ren π

def lower (cs : List Cls) (n : ℕ) : List Cls := cs.filter fun c => decide (c.lev < n)

def famsOf (cs : List Cls) : List Fam := cs.flatMap fun c => allPerms.map fun π => ⟨WordTr c.Vf, π⁻¹, c.lev⟩

theorem mem_famsOf {cs : List Cls} {c : Cls} (hc : c ∈ cs) (π : EdgePerm) :
    (⟨WordTr c.Vf, π⁻¹, c.lev⟩ : Fam) ∈ famsOf cs := by
  refine List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨π, ?_, rfl⟩⟩
  cases π <;> simp [allPerms]

theorem trace_ren_eq {u : List Color} {l' : List Color} {h : EdgePerm} (hu : u = (c0 :: l').map ⇑(h⁻¹)) :
    trace (c0 :: l') = (trace u).map h := by
  subst hu
  rw [trace_map, List.map_map]
  conv_lhs => rw [← List.map_id (trace (c0 :: l'))]
  congr 1; funext c; simp

/-- **All levels** (landing and cover given as language facts). -/
theorem coclosure_levels' (V0 Vall : VA) (cs : List Cls)
    (hs : ∀ c ∈ cs, WordStep c.Vf (c.U.ren c.h))
    (hinc : ∀ c ∈ cs, ∀ u, c.U.Acc u → ∃ B ∈ V0 :: copies (lower cs c.lev), B.Acc u)
    (hcov : ∀ u, Vall.Acc u → ∃ B ∈ V0 :: copies cs, B.Acc u) :
    ∀ et, WordTr Vall et → KempeCoclosure (GoodTr V0) et := by
  have hstep : StepOK (famsOf cs) (GoodTr V0) := by
    intro F hF et hT w hw
    obtain ⟨c, hc, hF⟩ := List.mem_flatMap.1 hF
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hF
    obtain ⟨l, hacc, hch, hl, rfl⟩ := hT
    obtain ⟨l', hacc', hm'⟩ := hs c hc hacc hch hl hw
    refine ⟨_, hm', ?_⟩
    have hU := acc_ren hacc'
    obtain ⟨B, hB, hBacc⟩ := hinc c hc _ hU
    have hinv : ((π⁻¹)⁻¹ : EdgePerm) = π := inv_inv π
    simp only [hinv]
    have htr := trace_ren_eq (h := c.h) (rfl : (c0 :: l').map ⇑(c.h⁻¹) = _)
    rcases List.mem_cons.1 hB with rfl | hB
    · left
      refine ⟨π * c.h, l'.map ⇑(c.h⁻¹), ?_, ?_⟩
      · simpa using hBacc
      · rw [htr, List.map_map]; simp only [List.map_cons, EdgePerm.apply_zero]
        congr 1; funext x; simp
    · right
      obtain ⟨c', hc', hB⟩ := List.mem_flatMap.1 hB
      obtain ⟨π', -, rfl⟩ := List.mem_map.1 hB
      obtain ⟨hc'm, hlev⟩ := List.mem_filter.1 hc'
      have hlev : c'.lev < c.lev := by simpa using hlev
      refine ⟨⟨WordTr c'.Vf, ((π * c.h) * π')⁻¹, c'.lev⟩, mem_famsOf hc'm _, hlev, ?_⟩
      have hA := acc_ren hBacc
      have hpr := proper_of_matchg hm'
      refine ⟨(l'.map ⇑(c.h⁻¹)).map ⇑(π'⁻¹), ?_, ?_, ?_, ?_⟩
      · simpa using hA
      · have heq : ⇑(π'⁻¹ * c.h⁻¹) = fun x => π'⁻¹ (c.h⁻¹ x) := funext (EdgePerm.mul_apply _ _)
        have := chain_map (π'⁻¹ * c.h⁻¹) c0 l' hpr.1
        rw [heq] at this
        simpa [List.map_map, Function.comp_def] using this
      · have heq : ⇑(π'⁻¹ * c.h⁻¹) = fun x => π'⁻¹ (c.h⁻¹ x) := funext (EdgePerm.mul_apply _ _)
        have := lastD_map (π'⁻¹ * c.h⁻¹) l' hpr.2
        rw [heq] at this
        simpa [List.map_map, Function.comp_def] using this
      · show (List.map ⇑π (trace (c0 :: l'))).map ⇑((π * c.h * π')⁻¹) = _
        rw [← trace_map, ← trace_map, List.map_map, List.map_map]
        simp only [List.map_cons, EdgePerm.apply_zero]
        congr 1
        · simp
  refine coclosure_of_cover (famsOf cs) (GoodTr V0) (WordTr Vall) (fun _ g h => goodTr_map h g) hstep ?_
  rintro et ⟨l, hacc, hc, hl, rfl⟩
  obtain ⟨B, hB, hBacc⟩ := hcov _ hacc
  rcases List.mem_cons.1 hB with rfl | hB
  · left
    exact ⟨1, l, hBacc, by simp⟩
  · right
    obtain ⟨c, hcm, hB⟩ := List.mem_flatMap.1 hB
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hB
    refine ⟨_, mem_famsOf hcm π, ?_⟩
    have hA := acc_ren hBacc
    simp only [List.map_cons, EdgePerm.apply_zero] at hA
    refine ⟨l.map ⇑(π⁻¹), hA, chain_map π⁻¹ c0 l hc |> (by simpa using ·), lastD_map _ l hl, ?_⟩
    show (trace (c0 :: l)).map ⇑(π⁻¹) = _
    rw [← trace_map]
    simp

/-- **All levels** (landing and cover by subset certificates). -/
theorem coclosure_levels (V0 Vall : VA) (cs : List Cls)
    (hs : ∀ c ∈ cs, WordStep c.Vf (c.U.ren c.h))
    (hinc : ∀ c ∈ cs, ∃ tab, InclU c.U (V0 :: copies (lower cs c.lev)) tab)
    (hcov : ∃ tab, InclU Vall (V0 :: copies cs) tab) :
    ∀ et, WordTr Vall et → KempeCoclosure (GoodTr V0) et :=
  coclosure_levels' V0 Vall cs hs
    (fun c hc u hu => by obtain ⟨tab, htab⟩ := hinc c hc; exact inclU htab hu)
    (fun u hu => by obtain ⟨tab, htab⟩ := hcov; exact inclU htab hu)

end FourColor.Sym

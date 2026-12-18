import FourColorGeometry.Sym.Incl

/-!
# Cover + per-class steps ⇒ Kempe co-closure for every word of an automaton (level-1 classes)

`Vall` is the automaton of all ring words to reduce. Each coloring class `Vf` (in its own color names, its step
proved into the extension automaton renamed by `h`) is used in all six color renamings `π`, because a raw word
meets a class only after renaming its colors. The cover is an `InclU` certificate from `Vall` into `V0` and the
renamed classes.
-/

namespace FourColor.Sym

open FourColor Color

theorem chain_map (g : EdgePerm) : ∀ (c : Color) (l : List Color), Chain c l → Chain (g c) (l.map g)
  | _, [], _ => trivial
  | _, d :: l, h => ⟨fun e => h.1 (EdgePerm.apply_injective g e), chain_map g d l h.2⟩

theorem lastD_map (g : EdgePerm) : ∀ (l : List Color), l.getLastD c0 ≠ c0 → (l.map g).getLastD c0 ≠ c0
  | [], h => h
  | [d], h => by
    change d ≠ c0 at h
    change g d ≠ c0
    intro e; exact h (EdgePerm.apply_eq_zero.1 e)
  | d :: d' :: l, h => by
    have := lastD_map g (d' :: l) (by simpa [List.getLastD] using h)
    simpa [List.getLastD] using this

/-- the class `Vf` read through the renaming `π` (its words are the `π`-images of its own words) -/
def famRen (Vf : VA) (π : EdgePerm) : Fam := ⟨WordTr Vf, π⁻¹, 1⟩

def allPerms : List EdgePerm := [.e123, .e132, .e213, .e231, .e312, .e321]

/-- a level-1 class in any renaming: its step lands in good traces -/
theorem step_level1' {Vf V0 : VA} {h : EdgePerm} (hs : WordStep Vf (V0.ren h)) (g : EdgePerm) :
    ∀ et, WordTr Vf et → ∀ w, matchg [] et w → ∃ et', matchg [] et' w ∧ GoodTr V0 (et'.map ⇑(g⁻¹)) := by
  rintro et ⟨l, hacc, hc, hl, rfl⟩ w hw
  obtain ⟨l', hacc', hm'⟩ := hs hacc hc hl hw
  refine ⟨_, hm', g⁻¹ * h, l'.map ⇑(h⁻¹), ?_, ?_⟩
  · have := acc_ren hacc'
    simpa using this
  · have e1 : (c0 :: l'.map ⇑(h⁻¹)) = (c0 :: l').map ⇑(h⁻¹) := by simp
    rw [e1, trace_map, List.map_map]
    congr 1; funext c; simp

/-- **Level-1 assembly with a cover.** -/
theorem coclosure_level1 (V0 Vall : VA) (cls : List (VA × EdgePerm))
    (hs : ∀ c ∈ cls, WordStep c.1 (V0.ren c.2))
    (tab : List (ℕ × List (ℕ × ℕ)))
    (hcov : InclU Vall (V0 :: cls.flatMap (fun c => allPerms.map (fun π => c.1.ren π))) tab) :
    ∀ et, WordTr Vall et → KempeCoclosure (GoodTr V0) et := by
  let fams := cls.flatMap (fun c => allPerms.map (fun π => famRen c.1 π))
  have hstep : StepOK fams (GoodTr V0) := by
    intro F hF et hT w hw
    obtain ⟨c, hc, hF⟩ := List.mem_flatMap.1 hF
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hF
    obtain ⟨et', hm, hg⟩ := step_level1' (hs c hc) π⁻¹ et hT w hw
    exact ⟨et', hm, Or.inl hg⟩
  refine coclosure_of_cover fams (GoodTr V0) (WordTr Vall) (fun _ g h => goodTr_map h g) hstep ?_
  rintro et ⟨l, hacc, hc, hl, rfl⟩
  obtain ⟨B, hB, hBacc⟩ := inclU hcov hacc
  rcases List.mem_cons.1 hB with rfl | hB
  · left
    exact ⟨1, l, hBacc, by simp⟩
  · right
    obtain ⟨c, hcm, hB⟩ := List.mem_flatMap.1 hB
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hB
    refine ⟨famRen c.1 π, List.mem_flatMap.2 ⟨c, hcm, List.mem_map.2 ⟨π, hπ, rfl⟩⟩, ?_⟩
    have hA := acc_ren hBacc
    simp only [List.map_cons, EdgePerm.apply_zero] at hA
    refine ⟨l.map ⇑(π⁻¹), ?_, chain_map π⁻¹ c0 l hc |> (by simpa using ·), lastD_map _ l hl, ?_⟩
    · simpa using hA
    · show (trace (c0 :: l)).map ⇑(π⁻¹) = _
      rw [← trace_map]
      simp

end FourColor.Sym

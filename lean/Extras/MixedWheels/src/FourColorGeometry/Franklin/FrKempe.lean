import FourColorGeometry.Franklin.FrSymData
/-! # Franklin family: one Kempe step for every contract word, every hub size

`Vall` accepts the normalised contract words `c0 c2 c0 (x c0)^m x` (`m ≥ 2`, `x ≠ c0`) in the Lean frame order.
The sparse certificate `FrK.check` (one Kempe change with skip letter `c1`, i.e. the color pair that keeps
the corner color `c0` and the color `c2` of `t` apart) lands every such word in the extension automaton `V0`. -/
namespace FourColor.Sym.FrK
open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse FourColor.Sym.Quot

theorem stepP : StepP V0 [cls] cls :=
  stepP_of fwdOK check bwdOK gf_not_start (fun u ⟨s, hs, _⟩ => by simp [K0, KA.va] at hs)

theorem map_one (u : List Color) : u.map ⇑(1 : EdgePerm) = u := by
  conv_rhs => rw [← List.map_id u]
  congr 1; funext x; cases x <;> rfl

/-- **Every contract word is in the Kempe co-closure of the words that extend into hub and wheel.** -/
theorem H : ∀ et, WordTr Vall et → KempeCoclosure (GoodTr V0) et := by
  refine coclosure_levelsP V0 Vall [cls] (fun c hc => by rw [List.mem_singleton] at hc; subst hc; exact stepP) ?_
  intro u hu
  refine ⟨Vall.ren 1, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨cls, by simp, List.mem_map.2 ⟨1, mem_allPerms _, rfl⟩⟩), ?_⟩
  have := ren_acc (g := 1) hu
  rwa [map_one] at this

end FourColor.Sym.FrK

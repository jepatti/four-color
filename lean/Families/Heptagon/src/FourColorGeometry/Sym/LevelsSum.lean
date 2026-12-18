import FourColorGeometry.Sym.Sum

/-! Helpers for `coclosure_levels'`: landing automata given as `VA.sum`; renaming by `e123` changes nothing. -/

namespace FourColor.Sym

open FourColor Color

/-- landing condition of a class whose landing automaton is a checked sum of allowed automata -/
theorem hinc_of_sum {Bs : List VA} {U : VA} {comps : List (ℕ × VA)} (hU : U = VA.sum comps)
    (hb : (comps.all fun p => boundB p.1 p.2) = true) (hmem : ∀ p ∈ comps, p.2 ∈ Bs) :
    ∀ u, U.Acc u → ∃ B ∈ Bs, B.Acc u := by
  intro u hu
  subst hU
  obtain ⟨p, hp, h⟩ := sum_acc hb hu
  exact ⟨p.2, hmem p hp, h⟩

/-- a level-1 class lands in `V0` itself -/
theorem hinc_self {V0 : VA} {Bs : List VA} : ∀ u, V0.Acc u → ∃ B ∈ V0 :: Bs, B.Acc u :=
  fun _ h => ⟨V0, List.mem_cons_self, h⟩

theorem ren_e123 (V : VA) : V.ren EdgePerm.e123 = V := by
  rcases V with ⟨E, st, acc⟩
  simp only [VA.ren, renE, VA.mk.injEq, and_true]
  conv_rhs => rw [← List.map_id E]
  congr 1; funext e
  rcases e with ⟨a, c, b⟩
  cases c <;> rfl

theorem mem_copies {cs : List Cls} {c : Cls} (hc : c ∈ cs) {π : EdgePerm} (hπ : π ∈ allPerms) :
    c.Vf.ren π ∈ copies cs :=
  List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨π, hπ, rfl⟩⟩

theorem mem_copies_lower {cs : List Cls} {c : Cls} {n : ℕ} (hc : c ∈ cs) (hl : c.lev < n) {π : EdgePerm}
    (hπ : π ∈ allPerms) : c.Vf.ren π ∈ copies (lower cs n) :=
  mem_copies (List.mem_filter.2 ⟨hc, by simpa using hl⟩) hπ

theorem mem_of_get? {α : Type} {l : List α} {k : ℕ} {a : α} (h : l[k]? = some a) : a ∈ l :=
  List.mem_of_getElem? h

end FourColor.Sym

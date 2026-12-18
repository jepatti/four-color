-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.CfQuiz
import FourColor.RedPart

/-!
# Quiz trees of a list of configurations

The generic half of the port's `FourColor.TheQuizTree` (`quizTreeOf`,
`cfquizTree`, `fit_cfquizTree`), copied without its configuration data, so
that a proof can build the quiz tree of its own configurations.
-/

namespace FourColor.WinnMayer

open FourColor FourColor.Hypermap

/-- Store a list of quizzes, each with its symmetry flag, one after another.
Storing can only fail by destroying the branching structure of the tree, which
is detected by the shape of the result. -/
def quizTreeRec : QuizTree → List (Quiz × Bool) → QuizTree
  | qt, [] => qt
  | qt, (qz, sym) :: qzs =>
      match QuizTree.storeCfQz qz sym qt with
      | .hubNode t₅₈ t₉ t₁₀ t₁₁ => quizTreeRec (.hubNode t₅₈ t₉ t₁₀ t₁₁) qzs
      | _ => .nil

/-- The quiz tree testing for all the quizzes of `qzs`. -/
def quizTreeOf (qzs : List (Quiz × Bool)) : QuizTree := quizTreeRec QuizTree.empty qzs

/-- Store the quizzes of a list of configurations, one after another. -/
def cfquizTreeRec (qt : QuizTree) (cfs : List Config) : QuizTree :=
  quizTreeRec qt (cfs.map fun cf => (cfquiz cf, cf.sym))

/-- The quiz tree testing for all the configurations of `cfs`. -/
def cfquizTree (cfs : List Config) : QuizTree := cfquizTreeRec QuizTree.empty cfs

/-- The quiz tree of a list of configurations is the quiz tree of their
quizzes. -/
theorem cfquizTree_eq (cfs : List Config) :
    cfquizTree cfs = quizTreeOf (cfs.map fun cf => (cfquiz cf, cf.sym)) := rfl

namespace Hypermap
open FourColor.Hypermap
open FourColor FourColor.Hypermap

variable {D : Type*} [Finite D] {G : Hypermap D}

/-- If a tree built from a list of quizzes fits at a dart, then one of those
quizzes is a right quiz that fits somewhere, in the map or in its mirror. -/
theorem fit_quizTreeRec (hp : G.Plain) (hc : G.Cubic) (x : D) :
    ∀ (qzs : List (Quiz × Bool)) (qt : QuizTree), ¬ G.Fit x qt →
      G.Fit x (quizTreeRec qt qzs) →
      ∃ p ∈ qzs, p.1.IsQuizR ∧
        ((∃ y, G.Fitqz y p.1) ∨ ∃ y, G.mirror.Fitqz y p.1) := by
  intro qzs
  induction qzs with
  | nil =>
    intro qt hqt h
    exact absurd h hqt
  | cons p qzs ih =>
    obtain ⟨qz, sym⟩ := p
    intro qt hqt h
    rw [quizTreeRec] at h
    cases hq : QuizTree.storeCfQz qz sym qt with
    | nil => rw [hq] at h; exact absurd h (G.not_fit_nil x)
    | leaf _ _ _ _ => rw [hq] at h; exact absurd h (G.not_fit_nil x)
    | node _ _ _ _ => rw [hq] at h; exact absurd h (G.not_fit_nil x)
    | hubNode t₅₈ t₉ t₁₀ t₁₁ =>
      rw [hq] at h
      by_cases hfit : G.Fit x (QuizTree.storeCfQz qz sym qt)
      · rcases fit_storeCfQz hp hc x qz sym qt hfit with ⟨hqz, hex⟩ | hqt'
        · exact ⟨(qz, sym), List.mem_cons_self, hqz, hex⟩
        · exact absurd hqt' hqt
      · rw [hq] at hfit
        obtain ⟨p', hmem, hp'⟩ := ih _ hfit h
        exact ⟨p', List.mem_cons_of_mem _ hmem, hp'⟩

/-- If the quiz tree of a list of quizzes fits at a dart, then one of them is
found there, in the map or in its mirror. -/
theorem fit_quizTreeOf (hp : G.Plain) (hc : G.Cubic) (x : D) (qzs : List (Quiz × Bool))
    (h : G.Fit x (quizTreeOf qzs)) :
    ∃ p ∈ qzs, p.1.IsQuizR ∧
      ((∃ y, G.Fitqz y p.1) ∨ ∃ y, G.mirror.Fitqz y p.1) :=
  fit_quizTreeRec hp hc x qzs QuizTree.empty (G.not_fit_empty x) h

/-- If a tree built from the configurations fits at a dart, then one of the
configurations it holds is a right quiz that fits somewhere, in the map or in
its mirror. -/
theorem fit_cfquizTreeRec (hp : G.Plain) (hc : G.Cubic) (x : D)
    (cfs : List Config) (qt : QuizTree) (hqt : ¬ G.Fit x qt)
    (h : G.Fit x (cfquizTreeRec qt cfs)) :
    ∃ cf ∈ cfs, (cfquiz cf).IsQuizR ∧
      ((∃ y, G.Fitqz y (cfquiz cf)) ∨ ∃ y, G.mirror.Fitqz y (cfquiz cf)) := by
  obtain ⟨p, hmem, hp⟩ := fit_quizTreeRec hp hc x _ qt hqt h
  obtain ⟨cf, hcf, rfl⟩ := List.mem_map.1 hmem
  exact ⟨cf, hcf, hp⟩

/-- If the quiz tree of a list of configurations fits at a dart, then one of
those configurations is found there, in the map or in its mirror. -/
theorem fit_cfquizTree (hp : G.Plain) (hc : G.Cubic) (x : D) (cfs : List Config)
    (h : G.Fit x (cfquizTree cfs)) :
    ∃ cf ∈ cfs, (cfquiz cf).IsQuizR ∧
      ((∃ y, G.Fitqz y (cfquiz cf)) ∨ ∃ y, G.mirror.Fitqz y (cfquiz cf)) :=
  fit_cfquizTreeRec hp hc x cfs QuizTree.empty (G.not_fit_empty x) h

end Hypermap
end FourColor.WinnMayer

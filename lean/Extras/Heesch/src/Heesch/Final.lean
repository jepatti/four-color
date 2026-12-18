import WinnMayer.LiteralDef
import WinnMayer.QuizTree
import Heesch.RedR1
import Heesch.RedR2
import Heesch.RedR3
import Heesch.RedR4
import Heesch.RedR5
import Heesch.RedR6
import Heesch.RedR7
import Heesch.RedR8
import Heesch.RedR9
import Heesch.RedR10
import Heesch.RedR11
import Heesch.RedR12
import Heesch.RedR13
import Heesch.RedR14
import Heesch.RedR15
import Heesch.RedR16
import Heesch.RedR17
import Heesch.RedR18
import Heesch.RedR19
import FourColor.Embed
import Heesch.R18
import FourColor.Birkhoff

/-!
# Heesch 1972: the nineteen degree-5/7 configurations are reducible

* `heesch_reducible`: every configuration of `heeschConfigs` (R1..R19) is C-reducible in the port's sense
  (`CfReducible`: a valid contract, empty for none; every contract trace in the Kempe co-closure).
* `not_fit_heeschQuizTree`: no dart of a minimal counter-example fits the quiz tree of the eighteen
  configurations whose kernel has radius two (all but R18): none of them occurs in a minimal counter-example.
* `hR18_radius`: R18's kernel does NOT have radius two (kernel-checked), so the port's `cfquiz` and
  `Embeddable` do not apply to it; Heesch/R18.lean covers it with a pairwise radius condition
  (`not_embed_hR18`, `not_fitqz_hR18`). `heesch_no_fit` collects all nineteen.
* `heeschQuiz_real`: every quiz of the tree is real (guard against silently skipped `noquiz`).
-/

namespace FourColor.WinnMayer.Heesch

open FourColor FourColor.Hypermap

set_option maxRecDepth 100000

/-- Heesch's nineteen configurations, in his order. -/
def heeschConfigs : List Config := [hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9, hR10, hR11, hR12, hR13, hR14, hR15, hR16, hR17, hR18, hR19]

/-- The eighteen with a radius-two kernel (all but R18). -/
def heeschQuizConfigs : List Config := [hR1, hR2, hR3, hR4, hR5, hR6, hR7, hR8, hR9, hR10, hR11, hR12, hR13, hR14, hR15, hR16, hR17, hR19]

theorem heesch_reducible : ∀ cf ∈ heeschConfigs, CfReducible cf := by
  intro cf hcf
  simp only [heeschConfigs, List.mem_cons, List.not_mem_nil, or_false] at hcf
  rcases hcf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FourColor.Bulk.HeeschR1.cred
  · exact FourColor.Bulk.HeeschR2.cred
  · exact FourColor.Bulk.HeeschR3.cred
  · exact FourColor.Bulk.HeeschR4.cred
  · exact FourColor.Bulk.HeeschR5.cred
  · exact FourColor.Bulk.HeeschR6.cred
  · exact FourColor.Bulk.HeeschR7.cred
  · exact FourColor.Bulk.HeeschR8.cred
  · exact FourColor.Bulk.HeeschR9.cred
  · exact FourColor.Bulk.HeeschR10.cred
  · exact FourColor.Bulk.HeeschR11.cred
  · exact FourColor.Bulk.HeeschR12.cred
  · exact FourColor.Bulk.HeeschR13.cred
  · exact FourColor.Bulk.HeeschR14.cred
  · exact FourColor.Bulk.HeeschR15.cred
  · exact FourColor.Bulk.HeeschR16.cred
  · exact FourColor.Bulk.HeeschR17.cred
  · exact FourColor.Bulk.HeeschR18.cred
  · exact FourColor.Bulk.HeeschR19.cred

theorem heeschQuiz_sub : ∀ cf ∈ heeschQuizConfigs, cf ∈ heeschConfigs := by
  intro cf hcf
  simp only [heeschQuizConfigs, List.mem_cons, List.not_mem_nil, or_false] at hcf
  rcases hcf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [heeschConfigs]

/-- The radius-two test of the port passes for the eighteen, fails for R18. -/
theorem heeschQuiz_radius : heeschQuizConfigs.all (fun cf => cpradius2 cf.prog (cpksize cf.prog)) = true := by decide +kernel
/-- **Guard**: every configuration of the quiz tree compiles to a real quiz (a `noquiz` would be skipped
silently by `cfquizTree`, making `not_fit_heeschQuizTree` vacuous for it). -/
theorem heeschQuiz_real : heeschQuizConfigs.all (fun cf => decide (cfquiz cf).IsQuizR) = true := by
  decide +kernel

theorem hR18_radius : cpradius2 hR18.prog (cpksize hR18.prog) = false := by decide +kernel

literal_def heeschQuizTree : QuizTree := cfquizTree heeschQuizConfigs

theorem heeschQuizTree_eq : heeschQuizTree = cfquizTree heeschQuizConfigs := by decide +kernel

/-- **No configuration of Heesch's list except R18 occurs in a minimal counter-example** (as a fit of the quiz tree,
either orientation). -/
theorem not_fit_heeschQuizTree {D : Type} [Finite D] {G : Hypermap D}
    (hmin : G.MinimalCounterExample) (x : D) : ¬ G.Fit x heeschQuizTree := by
  intro hfit
  rw [heeschQuizTree_eq] at hfit
  obtain ⟨cf, hcf, hR, hex⟩ := Hypermap.fit_cfquizTree hmin.plain hmin.cubic x heeschQuizConfigs hfit
  obtain ⟨x₀, hvq⟩ := valid_cfquiz hR
  have hemb := embeddable_cfquiz hR
  have hpc : (cfmap cf).map.Plain := hemb.base.base.base.base.plain
  have hqc : (cfmap cf).map.Quasicubic (cfring cf) := hemb.base.base.base.base.quasicubic
  have hcr : (cfmap cf).map.CReducible (cfring cf) (cfcontract cf) :=
    heesch_reducible cf (heeschQuiz_sub cf hcf)
  rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact not_embed_reducible hemb hmin
      (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy) hcr
  · exact not_embed_reducible hemb hmin.mirror
      (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
        hpc hqc hvq hy) hcr

/-- **None of Heesch's nineteen configurations occurs in a minimal counter-example**: the eighteen with a
radius-two kernel through the quiz tree, R18 through its own quiz (`not_fitqz_hR18`, Heesch/R18.lean). -/
theorem heesch_no_fit {D : Type} [Finite D] {G : Hypermap D} (hmin : G.MinimalCounterExample) (x : D) :
    ¬ G.Fit x heeschQuizTree ∧ ¬ G.Fitqz x quizR18 ∧ ¬ G.mirror.Fitqz x quizR18 :=
  ⟨not_fit_heeschQuizTree hmin x, (not_fitqz_hR18 hmin x).1, (not_fitqz_hR18 hmin x).2⟩

/-- Embedding form, for any of the nineteen (R18 included) given an embeddable map and a preembedding. -/
theorem not_embed_heesch {cf : Config} (hcf : cf ∈ heeschConfigs) {Dm : Type*} [Finite Dm]
    {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hemb : (cfmap cf).map.Embeddable (cfring cf)) (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) : False :=
  not_embed_reducible hemb hmin hpre (heesch_reducible cf hcf)

end FourColor.WinnMayer.Heesch

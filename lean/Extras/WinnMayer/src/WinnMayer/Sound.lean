import WinnMayer.LiteralDef
import WinnMayer.QuizTree
import WinnMayer.RedA
import WinnMayer.RedB
import WinnMayer.RedC
import WinnMayer.RedD
import WinnMayer.RedE
import FourColor.Embed
import FourColor.Birkhoff

/-!
# The reducibility test on the configurations of this folder is sound

`freeQuizTree` is the quiz tree of the five configurations of `WinnMayer.Configs`,
computed while this file elaborates and checked against `cfquizTree` by the kernel.
`freeRedpart` is the port's `redpart` search on that tree; with the five
certificates it fits no dart of a minimal counter-example.
-/

namespace FourColor.WinnMayer

open FourColor FourColor.Hypermap

set_option maxRecDepth 100000

literal_def freeQuizTree : QuizTree := cfquizTree freeConfigs

theorem freeQuizTree_eq : freeQuizTree = cfquizTree freeConfigs := by decide +kernel

/-- The reducibility test of this proof. -/
def freeRedpart : Part → Bool := redpart freeQuizTree

theorem freeConfigs_reducible : ∀ cf ∈ freeConfigs, CfReducible cf := by
  intro cf hcf
  simp only [freeConfigs, List.mem_cons, List.not_mem_nil, or_false] at hcf
  rcases hcf with rfl | rfl | rfl | rfl | rfl
  · exact RedA.cred
  · exact RedB.cred
  · exact RedC.cred
  · exact RedD.cred
  · exact RedE.cred

/-- Soundness of a reducibility test (the port's `RedpartSound`, restated here so
that this proof does not import the port's presentation layer). -/
def RedpartSound (redp : Part → Bool) : Prop :=
  ∀ {D : Type} [Finite D] (G : Hypermap D), G.MinimalCounterExample →
    ∀ (y : D) (q : Part), redp q = true → ¬ G.ExactFitp y q

theorem not_fit_freeQuizTree {D : Type} [Finite D] {G : Hypermap D}
    (hmin : G.MinimalCounterExample) (x : D) : ¬ G.Fit x freeQuizTree := by
  intro hfit
  rw [freeQuizTree_eq] at hfit
  obtain ⟨cf, hcf, hR, hex⟩ := Hypermap.fit_cfquizTree hmin.plain hmin.cubic x freeConfigs hfit
  obtain ⟨x₀, hvq⟩ := valid_cfquiz hR
  have hemb := embeddable_cfquiz hR
  have hpc : (cfmap cf).map.Plain := hemb.base.base.base.base.plain
  have hqc : (cfmap cf).map.Quasicubic (cfring cf) := hemb.base.base.base.base.quasicubic
  have hcr : (cfmap cf).map.CReducible (cfring cf) (cfcontract cf) :=
    freeConfigs_reducible cf hcf
  rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact not_embed_reducible hemb hmin
      (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy) hcr
  · exact not_embed_reducible hemb hmin.mirror
      (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
        hpc hqc hvq hy) hcr

theorem freeRedpart_sound : RedpartSound freeRedpart := by
  intro D _ G hmin y q hq
  exact no_fit_redpart hmin.plainCubicPentagonal (not_fit_freeQuizTree hmin) hq y

end FourColor.WinnMayer

import WinnMayer.LiteralDef
import WinnMayer.Sound
import WinnMayer.QuizTree
import WinnMayer.RedA
import WinnMayer.RedB
import WinnMayer.RedC
import WinnMayer.RedD
import WinnMayer.RedE
import WinnMayer.L2.RedF
import WinnMayer.L2.RedG
import WinnMayer.L2.RedH
import FourColor.Embed
import FourColor.Birkhoff

/-! Reducibility test of the local lemma L₂: the port's `redpart` on the quiz tree of the eight
configurations `l2Configs`, sound by the eight certificates. -/

namespace FourColor.WinnMayer.L2

open FourColor FourColor.Hypermap

set_option maxRecDepth 100000

literal_def l2QuizTree : QuizTree := cfquizTree l2Configs

theorem l2QuizTree_eq : l2QuizTree = cfquizTree l2Configs := by decide +kernel

/-- The reducibility test of this proof. -/
def l2Redpart : Part → Bool := redpart l2QuizTree

theorem l2Configs_reducible : ∀ cf ∈ l2Configs, CfReducible cf := by
  intro cf hcf
  simp only [l2Configs, List.mem_cons, List.not_mem_nil, or_false] at hcf
  rcases hcf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact RedA.cred
  · exact RedB.cred
  · exact RedC.cred
  · exact RedD.cred
  · exact RedE.cred
  · exact RedF.cred
  · exact RedG.cred
  · exact RedH.cred

theorem not_fit_l2QuizTree {D : Type} [Finite D] {G : Hypermap D}
    (hmin : G.MinimalCounterExample) (x : D) : ¬ G.Fit x l2QuizTree := by
  intro hfit
  rw [l2QuizTree_eq] at hfit
  obtain ⟨cf, hcf, hR, hex⟩ := Hypermap.fit_cfquizTree hmin.plain hmin.cubic x l2Configs hfit
  obtain ⟨x₀, hvq⟩ := valid_cfquiz hR
  have hemb := embeddable_cfquiz hR
  have hpc : (cfmap cf).map.Plain := hemb.base.base.base.base.plain
  have hqc : (cfmap cf).map.Quasicubic (cfring cf) := hemb.base.base.base.base.quasicubic
  have hcr : (cfmap cf).map.CReducible (cfring cf) (cfcontract cf) :=
    l2Configs_reducible cf hcf
  rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact not_embed_reducible hemb hmin
      (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy) hcr
  · exact not_embed_reducible hemb hmin.mirror
      (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
        hpc hqc hvq hy) hcr

theorem l2Redpart_sound : RedpartSound l2Redpart := by
  intro D _ G hmin y q hq
  exact no_fit_redpart hmin.plainCubicPentagonal (not_fit_l2QuizTree hmin) hq y

end FourColor.WinnMayer.L2

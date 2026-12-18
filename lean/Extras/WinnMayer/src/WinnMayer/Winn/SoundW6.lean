import WinnMayer.Winn.RedW6
import WinnMayer.Mayer.MSound

/-! Soundness of the quiz tree of the wheel 6:556666. -/

namespace FourColor.WinnMayer.Winn

open FourColor FourColor.Hypermap

set_option maxRecDepth 100000

literal_def w6QuizTree : QuizTree := cfquizTree [cw6_0]

theorem w6QuizTree_eq : w6QuizTree = cfquizTree [cw6_0] := by decide +kernel

theorem not_fit_w6QuizTree {D : Type} [Finite D] {G : Hypermap D}
    (hmin : G.MinimalCounterExample) (x : D) : ¬ G.Fit x w6QuizTree := by
  intro hfit
  rw [w6QuizTree_eq] at hfit
  obtain ⟨cf, hcf, hR, hex⟩ := Hypermap.fit_cfquizTree hmin.plain hmin.cubic x [cw6_0] hfit
  obtain ⟨x₀, hvq⟩ := valid_cfquiz hR
  have hemb := embeddable_cfquiz hR
  have hpc : (cfmap cf).map.Plain := hemb.base.base.base.base.plain
  have hqc : (cfmap cf).map.Quasicubic (cfring cf) := hemb.base.base.base.base.quasicubic
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcf
  subst hcf
  rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact not_embed_reducible hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy) RedW6.cred
  · exact not_embed_reducible hemb hmin.mirror
      (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
        hpc hqc hvq hy) RedW6.cred

theorem w6Redpart_sound : RedpartSound (redpart w6QuizTree) := by
  intro D _ G hmin y q hq
  exact no_fit_redpart hmin.plainCubicPentagonal (not_fit_w6QuizTree hmin) hq y

end FourColor.WinnMayer.Winn

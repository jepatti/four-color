import WinnMayer.Mayer.Leaf
import WinnMayer.Lift.ReducibleW5
import WinnMayer.Mayer.RedM1
import WinnMayer.Mayer.RedM2
import WinnMayer.Mayer.RedM8
import WinnMayer.Mayer.RedM12
import WinnMayer.Mayer.RedM24
import WinnMayer.Mayer.RedM26
import WinnMayer.Mayer.RedM33
import WinnMayer.Mayer.RedM47
import WinnMayer.Mayer.RedM59
import WinnMayer.Mayer.RedM76
import WinnMayer.Mayer.RedM100
import FourColor.Embed
import FourColor.Birkhoff
import FourColor.Present

/-! Soundness of the Mayer-case reducibility test: the port's `redpart` on the quiz tree of the
twelve configurations `mayerUsed`; eleven by bulk certificates (`CfReducible`), W5 by the
short-trail lemma and a hybrid certificate (`not_embed_cfW5`). -/

namespace FourColor.WinnMayer.Mayer

open FourColor FourColor.Hypermap

set_option maxRecDepth 100000

theorem mayerQuizTree_eq : mayerQuizTree = cfquizTree mayerUsed := by decide +kernel

theorem not_fit_mayerQuizTree {D : Type} [Finite D] {G : Hypermap D}
    (hmin : G.MinimalCounterExample) (x : D) : ¬ G.Fit x mayerQuizTree := by
  intro hfit
  rw [mayerQuizTree_eq] at hfit
  obtain ⟨cf, hcf, hR, hex⟩ := Hypermap.fit_cfquizTree hmin.plain hmin.cubic x mayerUsed hfit
  obtain ⟨x₀, hvq⟩ := valid_cfquiz hR
  have hemb := embeddable_cfquiz hR
  have hpc : (cfmap cf).map.Plain := hemb.base.base.base.base.plain
  have hqc : (cfmap cf).map.Quasicubic (cfring cf) := hemb.base.base.base.base.quasicubic
  have key : ∀ {E : Type} [Finite E] {Gm : Hypermap E} {h : (cfmap cf).Dart → E},
      Gm.MinimalCounterExample →
      Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z} → False := by
    intro E _ Gm h hm hpre
    simp only [mayerUsed, List.mem_cons, List.not_mem_nil, or_false] at hcf
    rcases hcf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact not_embed_reducible hemb hm hpre RedM1.cred
    · exact not_embed_reducible hemb hm hpre RedM2.cred
    · exact not_embed_reducible hemb hm hpre RedM8.cred
    · exact not_embed_reducible hemb hm hpre RedM12.cred
    · exact not_embed_reducible hemb hm hpre RedM24.cred
    · exact not_embed_reducible hemb hm hpre RedM26.cred
    · exact not_embed_reducible hemb hm hpre RedM33.cred
    · exact not_embed_reducible hemb hm hpre RedM47.cred
    · exact not_embed_reducible hemb hm hpre RedM59.cred
    · exact not_embed_reducible hemb hm hpre RedM76.cred
    · exact not_embed_reducible hemb hm hpre RedM100.cred
    · exact not_embed_cfW5 hemb hm hpre
  rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact key hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
  · exact key hmin.mirror
      (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
        hpc hqc hvq hy)

theorem mayerRedpart_sound : RedpartSound (redpart mayerQuizTree) := by
  intro D _ G hmin y q hq
  exact no_fit_redpart hmin.plainCubicPentagonal (not_fit_mayerQuizTree hmin) hq y

end FourColor.WinnMayer.Mayer

-- Modified copy of FourColor/RedpartSound.lean from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Present
import FourColor.KeptTree
import FourColor.CfReducible
import FourColor.Embed
import FourColor.Lean632.ReducibleX
import FourColor.Lean632.ReducibleY
import FourColor.Lean632.ReducibleZ
import FourColor.Lean632.ReducibleW
import FourColor.Lean632.ReducibleP315
import FourColor.Lean632.ReducibleP475
import FourColor.Lean632.ReducibleP500
import FourColor.Lean632.ReducibleP477
import FourColor.Lean632.ReducibleP243
import FourColor.Lean632.ReducibleP386
import FourColor.Lean632.ReducibleP164
import FourColor.Genred.NotEmbedG
import FourColor.Genred.NotEmbedG3
import FourColor.Genred.NotEmbedG4
import FourColor.Count.Piece1014
import FourColor.Count.Piece553
import FourColor.Count.Piece465
import FourColor.Count.Piece186

/-!
# The reducibility test is sound

Tying the two halves of the development together.  `redpart` decides that every
2-neighbourhood matching a part contains an embedded configuration kernel; the
embedding theorem says a minimal counter-example contains no embedded kernel of
a reducible configuration.  So, granted that every configuration in the
database is reducible, a part `redpart` accepts fits no dart of a minimal
counter-example — which is exactly what the presentation scripts assume.
-/

namespace FourColor

/-- Every kept configuration of the port is C-reducible (the new configurations
cfX, cfY, cfZ, cfW, cfP315, cfP475, cfP500, cfP477, cfP243, cfP386, cfP164, cfG1, cfG2, cfG3, cfG4 and the block-count reducible pieces Count.Piece1014.cfP, Count.Piece553.cfP, Count.Piece465.cfP, Count.Piece186.cfP are proved separately, by `Hypermap.not_embed_cf…`). -/
def Reducibility : Prop := ∀ cf ∈ keptOldConfigs, CfReducible cf

/-- Kept configurations given by index are C-reducible. -/
def KeptRed (l : List ℕ) : Prop := ∀ i ∈ l, CfReducible theConfigs[i]!

theorem KeptRed.nil : KeptRed [] := by simp [KeptRed]

theorem KeptRed.cons {i : ℕ} {l : List ℕ} (h : CfReducible theConfigs[i]!) (hl : KeptRed l) :
    KeptRed (i :: l) := by
  intro j hj
  rcases List.mem_cons.1 hj with rfl | hj
  · exact h
  · exact hl j hj

theorem KeptRed.append {l m : List ℕ} (hl : KeptRed l) (hm : KeptRed m) : KeptRed (l ++ m) := by
  intro j hj
  rcases List.mem_append.1 hj with hj | hj
  · exact hl j hj
  · exact hm j hj

/-- A single certificate of the port gives the reducibility of its configuration. -/
theorem cert_one (i : ℕ) (h : ReducibleInRange i (i + 1) theConfigs) : CfReducible theConfigs[i]! :=
  h i le_rfl (Nat.lt_succ_self i)

theorem reducibility_of_kept (h : KeptRed keptIdx) : Reducibility := by
  intro cf hcf
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hcf
  exact h i hi

namespace Hypermap

variable {D : Type} [Finite D] {G : Hypermap D}

/-- The kept quiz tree fits nowhere in a minimal counter-example. -/
theorem not_fit_keptQuizTree (hred : Reducibility) (hmin : G.MinimalCounterExample)
    (x : D) : ¬ G.Fit x keptQuizTree := by
  intro hfit
  obtain ⟨cf, hcf, hR, hex⟩ := fit_keptQuizTree hmin.plain hmin.cubic x hfit
  obtain ⟨x₀, hvq⟩ := valid_cfquiz hR
  rcases List.mem_append.mp hcf with hcf | hcf
  swap
  · -- the new configurations, with their long contracts
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcf
    rcases hcf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfX).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfX).map.Quasicubic (cfring cfX) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfX hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfX hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfY).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfY).map.Quasicubic (cfring cfY) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfY hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfY hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfZ).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfZ).map.Quasicubic (cfring cfZ) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfZ hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfZ hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfW).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfW).map.Quasicubic (cfring cfW) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfW hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfW hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfP315).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfP315).map.Quasicubic (cfring cfP315) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfP315 hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfP315 hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfP475).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfP475).map.Quasicubic (cfring cfP475) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfP475 hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfP475 hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfP500).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfP500).map.Quasicubic (cfring cfP500) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfP500 hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfP500 hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfP477).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfP477).map.Quasicubic (cfring cfP477) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfP477 hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfP477 hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfP243).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfP243).map.Quasicubic (cfring cfP243) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfP243 hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfP243 hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfP386).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfP386).map.Quasicubic (cfring cfP386) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfP386 hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfP386 hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfP164).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfP164).map.Quasicubic (cfring cfP164) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfP164 hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfP164 hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfG1).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfG1).map.Quasicubic (cfring cfG1) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfG1 hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfG1 hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfG2).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfG2).map.Quasicubic (cfring cfG2) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfG2 hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfG2 hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfG3).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfG3).map.Quasicubic (cfring cfG3) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfG3 hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfG3 hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap cfG4).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap cfG4).map.Quasicubic (cfring cfG4) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact not_embed_cfG4 hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact not_embed_cfG4 hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap Count.Piece1014.cfP).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap Count.Piece1014.cfP).map.Quasicubic (cfring Count.Piece1014.cfP) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact Count.Piece1014.not_embed hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact Count.Piece1014.not_embed hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap Count.Piece553.cfP).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap Count.Piece553.cfP).map.Quasicubic (cfring Count.Piece553.cfP) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact Count.Piece553.not_embed hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact Count.Piece553.not_embed hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap Count.Piece465.cfP).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap Count.Piece465.cfP).map.Quasicubic (cfring Count.Piece465.cfP) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact Count.Piece465.not_embed hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact Count.Piece465.not_embed hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)
    · have hemb := embeddable_cfquiz hR
      have hpc : (cfmap Count.Piece186.cfP).map.Plain := hemb.base.base.base.base.plain
      have hqc : (cfmap Count.Piece186.cfP).map.Quasicubic (cfring Count.Piece186.cfP) := hemb.base.base.base.base.quasicubic
      rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact Count.Piece186.not_embed hemb hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
      · exact Count.Piece186.not_embed hemb hmin.mirror
          (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
            hpc hqc hvq hy)

  have hemb := embeddable_cfquiz hR
  have hpc : (cfmap cf).map.Plain := hemb.base.base.base.base.plain
  have hqc : (cfmap cf).map.Quasicubic (cfring cf) := hemb.base.base.base.base.quasicubic
  have hcr : (cfmap cf).map.CReducible (cfring cf) (cfcontract cf) := hred cf hcf
  rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact not_embed_reducible hemb hmin
      (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy) hcr
  · exact not_embed_reducible hemb hmin.mirror
      (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
        hpc hqc hvq hy) hcr

end Hypermap

/-- **The reducibility test is sound**: a part `redpart` accepts fits no dart of
a minimal counter-example.  This is the hypothesis the presentation scripts
carry, so with it every `excludeN` becomes unconditional. -/
theorem redpartSound_theRedpart (hred : Reducibility) : RedpartSound theRedpart := by
  intro D _ G hmin y q hq
  exact Hypermap.no_fit_redpart hmin.plainCubicPentagonal
    (Hypermap.not_fit_keptQuizTree hred hmin) hq y

end FourColor

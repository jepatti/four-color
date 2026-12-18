import FourColorGeometry.MW.MWSix
import WinnMayer.QuizTree
import WinnMayer.LiteralDef

/-! # The hexagon surrounded by six hexagons (6:666666) is not in a minimal counterexample

This closes the case Winn's lemma for degree 6 left open: the even hexagon wheel `not_embed_six`
at hub degree 6, attached to arities through the quiz tree of its own program. -/

namespace FourColor.MW

open _root_.List FourColor FourColor.Hypermap FourColor.WinnMayer

set_option maxRecDepth 100000

/-- the wheel 6:666666 with its spider contract -/
def cf66 : Config := cfMW (replicate (2 * 1 + 2) true) true

literal_def w66QuizTree : QuizTree := cfquizTree [cf66]

theorem w66QuizTree_eq : w66QuizTree = cfquizTree [cf66] := by decide +kernel

theorem not_fit_w66QuizTree {D : Type} [Finite D] {G : Hypermap D}
    (hmin : G.MinimalCounterExample) (x : D) : ¬ G.Fit x w66QuizTree := by
  intro hfit
  rw [w66QuizTree_eq] at hfit
  obtain ⟨cf, hcf, hR, hex⟩ := Hypermap.fit_cfquizTree hmin.plain hmin.cubic x [cf66] hfit
  obtain ⟨x₀, hvq⟩ := valid_cfquiz hR
  have hemb := embeddable_cfquiz hR
  have hpc : (cfmap cf).map.Plain := hemb.base.base.base.base.plain
  have hqc : (cfmap cf).map.Quasicubic (cfring cf) := hemb.base.base.base.base.quasicubic
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcf
  subst hcf
  rcases hex with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact not_embed_six 1 hmin (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy)
  · exact not_embed_six 1 hmin.mirror
      (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
        hpc hqc hvq hy)

local instance (i : SubpartLoc) (j k : ℕ) (p : Part) : Decidable (Part.GoodSplit i j k p) := by
  unfold Part.GoodSplit
  split
  all_goals infer_instance

/-- force spoke `j` to arity exactly 6 -/
def six (j : ℕ) (p : Part) : Part := Part.splitPart .spoke j 6 true (Part.splitPart .spoke j 5 false p)

/-- the part: hub 6, all six spokes of arity 6, everything else free -/
def p66 : Part := six 5 (six 4 (six 3 (six 2 (six 1 (six 0 (Part.free 6))))))

theorem p66_red : redpart w66QuizTree p66 = true := by decide +kernel

/-- control: the quiz tree does not accept an arbitrary hexagon -/
theorem free6_not_red : redpart w66QuizTree (Part.free 6) = false := by decide +kernel

/-- **No hexagon of a minimal counterexample is surrounded by six hexagons.** -/
theorem hexagon_not_all_six {D : Type} [Finite D] {G : Hypermap D} (hmin : G.MinimalCounterExample)
    (x : D) (h6 : G.arity x = 6) (hall : ∀ j < 6, G.arity (G.edge (G.face^[j] x)) = 6) : False := by
  have hP := hmin.pentagonal
  have h0 : G.ExactFitp x (Part.free 6) := by rw [← h6]; exact G.exact_fitp_free hP x
  have step : ∀ (p : Part) (j : ℕ), j < 6 → Part.GoodSplit .spoke j 5 p →
      Part.GoodSplit .spoke j 6 (Part.splitPart .spoke j 5 false p) → G.ExactFitp x p →
      G.ExactFitp x (six j p) := by
    intro p j hj g1 g2 hf
    unfold six
    rw [G.exact_fitp_split hP .spoke j 6 _ g2 true x, G.exact_fitp_split hP .spoke j 5 p g1 false x]
    have := hall j hj
    refine ⟨?_, ?_, hf⟩
    · show G.arity (G.edge (G.face^[j] x)) ≤ 6; omega
    · show 5 < G.arity (G.edge (G.face^[j] x)); omega
  have h1 := step _ 0 (by omega) (by decide +kernel) (by decide +kernel) h0
  have h2 := step _ 1 (by omega) (by decide +kernel) (by decide +kernel) h1
  have h3 := step _ 2 (by omega) (by decide +kernel) (by decide +kernel) h2
  have h4 := step _ 3 (by omega) (by decide +kernel) (by decide +kernel) h3
  have h5 := step _ 4 (by omega) (by decide +kernel) (by decide +kernel) h4
  have h6' := step _ 5 (by omega) (by decide +kernel) (by decide +kernel) h5
  exact no_fit_redpart hmin.plainCubicPentagonal (not_fit_w66QuizTree hmin) p66_red x h6'

/-- **Winn's lemma for hexagons, complete**: in a minimal counterexample, a hexagon whose
neighbors all have arity at most 6 has a neighbor of arity other than 6 (so a pentagon). -/
theorem hexagon_has_non_six_neighbor {D : Type} [Finite D] {G : Hypermap D}
    (hmin : G.MinimalCounterExample) (x : D) (h6 : G.arity x = 6) :
    ∃ j < 6, G.arity (G.edge (G.face^[j] x)) ≠ 6 := by
  by_contra h
  push Not at h
  exact hexagon_not_all_six hmin x h6 h

end FourColor.MW

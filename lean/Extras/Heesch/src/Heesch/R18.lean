-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import Heesch.EmbedD
import Heesch.PairRad
import Heesch.RedR18
import WinnMayer.QuizTree

/-!
# Heesch's R18 does not occur in a minimal counter-example

R18's kernel has no radius-two centre (`hR18_radius` in Heesch/Final.lean), so the port's `cfquiz`
returns `noquiz` and its `Embeddable` fails. Here:
* `quizR18`: the port's quiz compiler `cfquizRec` run without the radius test; it is a right quiz,
  so it tests for R18 with good ring arities (`cfquizRec_valid`).
* `hR18_pair`: any two kernel faces of R18 share a kernel face at radius two (kernel-checked mask test,
  sound by `pairRad_of_check`), which is the kernel condition of `EmbeddableD` (Heesch/EmbedD.lean, the
  port's embedding development with that condition in place of radius two).
* `not_embed_hR18`: no preembedding of R18's kernel into a minimal counter-example (no embeddability
  hypothesis left: `embeddableD_hR18` proves it). `not_fitqz_hR18`: the quiz does not fit at any dart.
-/

namespace FourColor.WinnMayer.Heesch

open FourColor FourColor.Hypermap

/-- (Copies of three private helpers of the port's CfQuiz.lean.) -/
theorem rqsWalk_replicateH {D₀ : Type*} (G₀ : Hypermap D₀) : ∀ (n : ℕ) (p : List D₀),
    rqsWalk G₀ (List.replicate n initRingQuestion) p = [] := by
  intro n
  induction n with
  | zero => intro p; rw [List.replicate_zero, rqsWalk_nil_left]
  | succ n ih =>
    intro p
    cases p with
    | nil => rw [rqsWalk_nil_right]
    | cons u p =>
      rw [List.replicate_succ, rqsWalk_cons, ih p]
      rfl

theorem rqsFit_replicateH {D : Type*} (G : Hypermap D) : ∀ (p : List D),
    rqsFit G G id (List.replicate p.length initRingQuestion) p := by
  intro p
  induction p with
  | nil => exact trivial
  | cons x p ih =>
    rw [List.length_cons, List.replicate_succ]
    exact ⟨(Nat.zero_add _).symm, rfl, ih⟩

/-- The quiz of R18, compiled without the radius-two test. -/
def quizR18 : Quiz := cfquizRec hR18.prog (List.replicate (cprsize hR18.prog) initRingQuestion)

theorem quizR18_isQuizR : quizR18.IsQuizR := by decide +kernel

theorem configProg_hR18 : ConfigProg hR18.prog :=
  configProg_of_isQuizR hR18.prog _ (by decide) (by simp) quizR18_isQuizR

theorem hR18_pair : cpPairRad hR18.prog = true := by decide +kernel

/-- Ring arities and validity of R18's quiz (the port's `cfquizP` without the radius step). -/
theorem quizR18_valid :
    (∀ u ∈ (cfmap hR18).cpring, (cfmap hR18).map.GoodRingArity u) ∧
      ∃ x₀, (cfmap hR18).map.ValidQuiz (cfmap hR18).cpring x₀ quizR18 := by
  have hcp : ConfigProg hR18.prog := configProg_hR18
  have hR := quizR18_isQuizR
  unfold quizR18 at hR ⊢
  have hUr : (cpmap hR18.prog).map.Simple (cpmap hR18.prog).cpring :=
    (Hypermap.simple_append.mp (cpmap_simple hcp)).1
  have hqs : List.replicate (cprsize hR18.prog) initRingQuestion
      = List.replicate ((cpmap hR18.prog).cpring).length initRingQuestion := by
    rw [size_ring_cpmap]
  have hmapid : (cpmap hR18.prog).cpring.map (injcp [] hR18.prog) = (cpmap hR18.prog).cpring :=
    List.map_id _
  have hwalk : rqsWalk (cpmap (List.reverseAux [] hR18.prog)).map
      (List.replicate (cprsize hR18.prog) initRingQuestion)
      ((cpmap hR18.prog).cpring.map (injcp [] hR18.prog)) = [] :=
    rqsWalk_replicateH _ _ _
  have hrange : ∀ u : (cpmap hR18.prog).Dart, u ∈ Set.range (injcp [] hR18.prog) :=
    fun u => ⟨u, rfl⟩
  have hprop : RqsProper (cpmap (List.reverseAux [] hR18.prog)).map (cpmap hR18.prog).map
      (injcp [] hR18.prog) (cpmap (List.reverseAux [] hR18.prog)).cpring (cpmap hR18.prog).cpring
      (List.replicate (cprsize hR18.prog) initRingQuestion) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hqs]
      exact rqsFit_replicateH _ _
    · intro u _ hnr _
      exact absurd (hrange u) hnr
    · rw [hwalk, List.nil_append]
      exact hUr
    · intro u
      rw [hwalk, List.nil_append, hmapid]
      exact ⟨fun hc => Or.inr hc, fun hc => hc.elim (fun hnr => absurd (hrange u) hnr) id⟩
  exact cfquizRec_valid hR18.prog (Or.inr hcp) [] cubicProg_nil _ hprop hR

/-- **R18's map satisfies the weakened embedding requirements.** -/
theorem embeddableD_hR18 : (cfmap hR18).map.EmbeddableD (cfring hR18) := by
  have hcp : ConfigProg hR18.prog := configProg_hR18
  have hcub : CubicProg hR18.prog := hcp.cubicProg
  have hUr : (cpmap hR18.prog).map.Simple (cpmap hR18.prog).cpring :=
    (Hypermap.simple_append.mp (cpmap_simple hcp)).1
  have hqc : (cpmap hR18.prog).map.CubicOn {x | x ∉ (cpmap hR18.prog).cpring} := cpmap_cubic hcub
  have hset : {x : (cfmap hR18).Dart | (cfmap hR18).map.Kernel (cfring hR18) x}
      = {x | (cfmap hR18).map.Kernel (cfmap hR18).cpring x} := by
    ext x
    exact not_congr Hypermap.fband_reverse
  refine ⟨⟨⟨⟨⟨cpmap_plain hcub, ⟨?_, ?_⟩⟩,
    Hypermap.isCyclicChain_reverse_cpring, ?_⟩, cpmap_connected hcub⟩,
    Hypermap.simple_reverse.mpr hUr, cpmap_planar hcub, cpmap_bridgeless hcub⟩, ?_, ?_⟩
  · exact fun x hx => hqc.node_node_node x fun hc => hx (List.mem_reverse.mpr hc)
  · exact fun x hx => hqc.node_ne x fun hc => hx (List.mem_reverse.mpr hc)
  · exact List.nodup_reverse.mpr (Hypermap.nodup_cpring)
  · exact fun x hx => quizR18_valid.1 x (List.mem_reverse.mp hx)
  · rw [hset]
    exact pairRad_of_check hcp hR18_pair

/-- **R18 cannot be embedded in a minimal counter-example.** -/
theorem not_embed_hR18 {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap hR18).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap hR18).map Gm h {z | (cfmap hR18).map.Kernel (cfring hR18) z}) :
    False :=
  not_embed_reducibleD embeddableD_hR18 hmin hpre FourColor.Bulk.HeeschR18.cred

/-- **R18's quiz fits nowhere in a minimal counter-example**, in the map or its mirror. -/
theorem not_fitqz_hR18 {D : Type} [Finite D] {G : Hypermap D} (hmin : G.MinimalCounterExample) (y : D) :
    ¬ G.Fitqz y quizR18 ∧ ¬ G.mirror.Fitqz y quizR18 := by
  obtain ⟨-, x₀, h1, h2, h3, h4⟩ := quizR18_valid
  have hvq : (cfmap hR18).map.ValidQuiz (cfring hR18) x₀ quizR18 :=
    ⟨h1, h2, h3, fun y => (h4 y).trans (not_congr Hypermap.fband_reverse).symm⟩
  have hemb := embeddableD_hR18
  have hpc : (cfmap hR18).map.Plain := hemb.base.base.base.base.plain
  have hqc : (cfmap hR18).map.Quasicubic (cfring hR18) := hemb.base.base.base.base.quasicubic
  constructor
  · intro hy
    exact not_embed_reducibleD hemb hmin
      (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy) FourColor.Bulk.HeeschR18.cred
  · intro hy
    exact not_embed_reducibleD hemb hmin.mirror
      (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
        hpc hqc hvq hy) FourColor.Bulk.HeeschR18.cred

end FourColor.WinnMayer.Heesch

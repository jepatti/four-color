import Heesch.Final
import Heesch.Dis.UB

/-!
# Configuration fits on a patch (stage 4)

A quiz of the port visits darts by `node` and `edge` moves; as words: `node = [fi, e]`,
`edge = [e]`, and in the mirror map `node' = [e, f]`, `edge' = [fi, e, f]`.  If a sound patch
answers every visited arity as the quiz records, the quiz fits in `G` (or its mirror), which no
Heesch configuration does in a minimal counter-example.
-/

namespace FourColor.WinnMayer.Heesch.Dis

open FourColor FourColor.Hypermap FourColor.WinnMayer.Heesch

def qwords (nW' eW : List L3) : List L3 → Question → List (List L3)
  | _, .ask0 => []
  | p, .ask1 _ => [p]
  | p, .askL _ ql => p :: qwords nW' eW (p ++ (nW' ++ eW ++ nW')) ql
  | p, .askR _ qr => p :: qwords nW' eW (p ++ (eW ++ nW')) qr
  | p, .askLR _ ql qr =>
      p :: (qwords nW' eW (p ++ (nW' ++ eW ++ nW')) ql ++ qwords nW' eW (p ++ (eW ++ nW')) qr)
  | p, .askLL _ qll =>
      (p ++ (nW' ++ eW ++ nW') ++ (nW' ++ eW)) ::
        qwords nW' eW (p ++ (nW' ++ eW ++ nW') ++ (nW' ++ eW ++ nW')) qll
  | p, .askRR _ qrr => (p ++ (eW ++ nW')) :: qwords nW' eW (p ++ (eW ++ nW') ++ (eW ++ nW')) qrr

def qzwords (nW' eW p : List L3) (qz : Quiz) : List (List L3) :=
  qwords nW' eW p qz.fst ++ qwords nW' eW (p ++ eW) qz.snd

def nodeW (mir : Bool) : List L3 := if mir then [.e, .f] else [.fi, .e]
def edgeW (mir : Bool) : List L3 := if mir then [.fi, .e, .f] else [.e]

/-- The patch answers the quiz exactly as it records. -/
def fitP (t : Tab) (d : ℕ) (mir : Bool) (qz : Quiz) : Bool :=
  (qzwords (nodeW mir) (edgeW mir) [] qz).map (OP t d) == qz.flat.map some

section
variable {D : Type} [Finite D] {G : Hypermap D}

theorem walkq_words (H : Hypermap D) (nW' eW : List L3)
    (hN : ∀ y, H.node y = permW G nW' y) (hE : ∀ y, H.edge y = permW G eW y) (x0 : D) :
    ∀ (q : Question) (p : List L3),
      H.walkq (permW G p x0) q = (qwords nW' eW p q).map fun w => permW G w x0 := by
  have hR : ∀ p, H.qstepR (permW G p x0) = permW G (p ++ (eW ++ nW')) x0 := by
    intro p; simp [Hypermap.qstepR, hN, hE, permW_append]
  have hL : ∀ p, H.qstepL (permW G p x0) = permW G (p ++ (nW' ++ eW ++ nW')) x0 := by
    intro p; simp [Hypermap.qstepL, hN, hE, permW_append]
  intro q
  induction q with
  | ask0 => intro p; rfl
  | ask1 _ => intro p; rfl
  | askL _ ql ih => intro p; simp [Hypermap.walkq, qwords, hL, ih]
  | askR _ qr ih => intro p; simp [Hypermap.walkq, qwords, hR, ih]
  | askLR _ ql qr ihl ihr => intro p; simp [Hypermap.walkq, qwords, hL, hR, ihl, ihr]
  | askLL _ qll ih =>
    intro p
    simp only [Hypermap.walkq, qwords, hL, ← ih, List.map_cons]
    congr 1
    simp [hN, hE, permW_append]
  | askRR _ qrr ih =>
    intro p
    simp only [Hypermap.walkq, qwords, hR, ← ih, List.map_cons]

theorem node_mirror_word (hp : G.Plain) (y : D) : G.mirror.node y = permW G (nodeW true) y := by
  simp only [nodeW, permW, perm3, if_true]
  show G.node⁻¹ y = G.face (G.edge y)
  rw [Equiv.Perm.inv_eq_iff_eq, node_eq G hp]
  simp [Equiv.symm_apply_apply, hp.edge_edge]

theorem edge_mirror_word (hp : G.Plain) (y : D) : G.mirror.edge y = permW G (edgeW true) y := by
  simp only [edgeW, permW, perm3, if_true]
  show G.face (G.node y) = G.face (G.edge (G.face.symm y))
  rw [node_eq G hp]

theorem fitP_sound (hp : G.Plain) {x0 : D} {t : Tab} {φ : ℕ → D} (h : Inv G x0 t φ) {d : ℕ}
    (hd : d < t.n) (mir : Bool) (qz : Quiz) (hf : fitP t d mir qz = true) :
    (if mir then G.mirror else G).Fitqz (φ d) qz := by
  set H := if mir then G.mirror else G
  have hN : ∀ y, H.node y = permW G (nodeW mir) y := by
    intro y; cases mir
    · simp [H, nodeW, permW, perm3, node_eq G hp]
    · exact node_mirror_word hp y
  have hE : ∀ y, H.edge y = permW G (edgeW mir) y := by
    intro y; cases mir
    · simp [H, edgeW, permW, perm3]
    · exact edge_mirror_word hp y
  have har : ∀ y, H.arity y = G.arity y := by
    intro y; cases mir
    · rfl
    · exact G.arity_mirror y
  unfold Hypermap.Fitqz Hypermap.walkqz
  have h1 := walkq_words H _ _ hN hE (φ d) qz.fst []
  have h2 := walkq_words H _ _ hN hE (φ d) qz.snd (edgeW mir)
  simp only [permW] at h1
  rw [← hE] at h2
  rw [h1, h2, ← List.map_append, List.map_map]
  have hf' := beq_iff_eq.mp hf
  unfold qzwords at hf'
  have key : ∀ (ws : List (List L3)) (l : List ℕ), ws.map (OP t d) = l.map some →
      l = ws.map (H.arity ∘ fun w => permW G w (φ d)) := by
    intro ws
    induction ws with
    | nil => intro l hl; cases l <;> simp_all
    | cons w ws ih =>
      intro l hl
      cases l with
      | nil => simp at hl
      | cons a l =>
        simp only [List.map_cons, List.cons.injEq] at hl
        have := OP_sound hp h hd w a hl.1
        simp only [OG, Option.some.injEq] at this
        simp only [List.map_cons, Function.comp_apply, har, this, ih l hl.2]
  exact key _ _ hf'

end

/-! ## The nineteen quizzes and their exclusion -/

literal_def heeschQzs : List Quiz := heeschQuizConfigs.map cfquiz

theorem heeschQzs_eq : heeschQzs = heeschQuizConfigs.map cfquiz := by decide +kernel

/-- Quiz number `i`: the 18 radius-two configurations in order, then R18 (index 18). -/
def quizAt (i : ℕ) : Quiz := if i = 18 then quizR18 else heeschQzs.getD i ⟨.ask0, .ask0⟩

theorem not_fitqz_quizAt {D : Type} [Finite D] {G : Hypermap D} (hmin : G.MinimalCounterExample)
    {i : ℕ} (hi : i < 19) (y : D) : ¬ G.Fitqz y (quizAt i) ∧ ¬ G.mirror.Fitqz y (quizAt i) := by
  unfold quizAt
  split_ifs with h18
  · exact not_fitqz_hR18 hmin y
  · have hi' : i < heeschQuizConfigs.length := by simp [heeschQuizConfigs]; omega
    set cf := heeschQuizConfigs[i]
    have hcf : cf ∈ heeschQuizConfigs := List.getElem_mem hi'
    have hq : heeschQzs.getD i ⟨.ask0, .ask0⟩ = cfquiz cf := by
      rw [heeschQzs_eq]; simp [List.getD, cf, hi']
    rw [hq]
    have hR : (cfquiz cf).IsQuizR := by
      have := heeschQuiz_real
      rw [List.all_eq_true] at this
      exact of_decide_eq_true (this cf hcf)
    obtain ⟨x₀, hvq⟩ := valid_cfquiz hR
    have hemb := embeddable_cfquiz hR
    have hpc : (cfmap cf).map.Plain := hemb.base.base.base.base.plain
    have hqc : (cfmap cf).map.Quasicubic (cfring cf) := hemb.base.base.base.base.quasicubic
    have hcr : (cfmap cf).map.CReducible (cfring cf) (cfcontract cf) :=
      heesch_reducible cf (heeschQuiz_sub cf hcf)
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · exact not_embed_reducible hemb hmin
        (quiz_preembedding hmin.plain hmin.cubic hpc hqc hvq hy) hcr
    · exact not_embed_reducible hemb hmin.mirror
        (quiz_preembedding ((plain_mirror G).mpr hmin.plain) ((cubic_mirror G).mpr hmin.cubic)
          hpc hqc hvq hy) hcr

/-- **A configuration fit on a sound patch of a minimal counter-example is impossible.** -/
theorem fitP_false {D : Type} [Finite D] {G : Hypermap D} (hmin : G.MinimalCounterExample)
    {x0 : D} {t : Tab} {φ : ℕ → D} (h : Inv G x0 t φ) {d : ℕ} (hd : d < t.n) {i : ℕ} (hi : i < 19)
    (mir : Bool) (hf : fitP t d mir (quizAt i) = true) : False := by
  have := fitP_sound hmin.plain h hd mir _ hf
  cases mir
  · exact (not_fitqz_quizAt hmin hi _).1 this
  · exact (not_fitqz_quizAt hmin hi _).2 this

end FourColor.WinnMayer.Heesch.Dis

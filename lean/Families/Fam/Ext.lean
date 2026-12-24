module

public import Fam.StripCut
public import Fam.Chains
public import Fam.Sym.Words

@[expose] public section

/-!
# Words that extend to the inner faces, for every length of the run

An automaton reads the ring colors along the run and then those of the end piece. Each state has a label: a phase, and the colors
of the faces that later letters still see. `ExtOK` checks every edge once. `Piece.good` then says that every accepted ring word
extends to a coloring of the member of that length.
-/

namespace Fam

open _root_.List Color Fam.Sym
open FCT.Dred (Conf get_map_range get)

/-- the color of name `y` under the names `ns` colored `vs` -/
def lk : List ℕ → List Color → ℕ → Color
  | n :: ns, v :: vs, y => if y = n then v else lk ns vs y
  | _, _, _ => 0

theorem lk_append {ns : List ℕ} {vs : List Color} {ns' vs' y} (hl : ns.length = vs.length) (h : y ∈ ns) :
    lk (ns ++ ns') (vs ++ vs') y = lk ns vs y := by
  induction ns generalizing vs with
  | nil => simp at h
  | cons n ns ih =>
    match vs, hl with
    | v :: vs, hl =>
      simp only [cons_append, lk]
      split_ifs with hy
      · rfl
      · exact ih (by simpa using hl) (by simpa [hy] using h)

theorem lk_append_right {ns : List ℕ} {vs : List Color} {ns' vs' y} (hl : ns.length = vs.length) (h : y ∉ ns) :
    lk (ns ++ ns') (vs ++ vs') y = lk ns' vs' y := by
  induction ns generalizing vs with
  | nil => match vs, hl with | [], _ => rfl
  | cons n ns ih =>
    match vs, hl with
    | v :: vs, hl =>
      simp only [mem_cons, not_or] at h
      simp only [cons_append, lk, ite_eq_right h.1]
      exact ih (by simpa using hl) h.2

/-- one letter of the end piece: ring face `x`, the inner faces colored now, the pairs that must differ, the faces
still needed afterwards -/
structure TStep where
  x : ℕ
  new : List ℕ
  cons : List (ℕ × ℕ)
  live : List ℕ

/-- all color vectors -/
def vecs : ℕ → List (List Color)
  | 0 => [[]]
  | n + 1 => [c0, c1, c2, c3].flatMap fun c => (vecs n).map (c :: ·)

/-- the step `st` from colors `vs` of `ns`, by letter `c`, to colors `vt` of `st.live` -/
def stepOK (ns : List ℕ) (st : TStep) (vs : List Color) (c : Color) (vt : List Color) : Bool :=
  (vecs st.new.length).any fun nv =>
    let a := lk (ns ++ st.x :: st.new) (vs ++ c :: nv)
    (st.cons.all fun q => decide (a q.1 ≠ a q.2)) && decide (st.live.map a = vt)

/-- names later steps see are carried along -/
def wfS : List ℕ → List TStep → Bool
  | _, [] => true
  | ns, st :: r =>
    let K := ns ++ st.x :: st.new
    !ns.contains st.x && (st.cons.all fun q => K.contains q.1 && K.contains q.2) && (st.live.all fun y => K.contains y) &&
      (r.all fun s => (!K.contains s.x || st.live.contains s.x) &&
        s.cons.all fun q => (!K.contains q.1 || st.live.contains q.1) && (!K.contains q.2 || st.live.contains q.2)) &&
      wfS st.live r

theorem lk_map {a : ℕ → Color} : ∀ {ns : List ℕ} {y}, y ∈ ns → lk ns (ns.map a) y = a y
  | n :: ns, y, h => by
    simp only [map_cons, lk]
    split_ifs with hy
    · rw [hy]
    · exact lk_map (by simpa [hy] using h)

/-- colors of the end piece from step `ns` on -/
def TailCol (ns : List ℕ) (vs : List Color) (steps : List TStep) (ws : List Color) : Prop :=
  ∃ ψ : ℕ → Color, (∀ y ∈ ns, ψ y = lk ns vs y) ∧ ws = steps.map (fun s => ψ s.x) ∧
    ∀ s ∈ steps, ∀ q ∈ s.cons, ψ q.1 ≠ ψ q.2

theorem tail_step {ns : List ℕ} {st : TStep} {r : List TStep} {vs vt : List Color} {c : Color} {ws : List Color}
    (hl : ns.length = vs.length) (hw : wfS ns (st :: r) = true) (hs : stepOK ns st vs c vt = true)
    (h : TailCol st.live vt r ws) : TailCol ns vs (st :: r) (c :: ws) := by
  classical
  obtain ⟨ψ, h1, h2, h3⟩ := h
  simp only [stepOK, any_eq_true, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨nv, hnv, hcons, rfl⟩ := hs
  simp only [wfS, Bool.and_eq_true, all_eq_true, Bool.or_eq_true, Bool.not_eq_true', contains_iff_mem] at hw
  obtain ⟨⟨⟨⟨w1, w2⟩, w3⟩, w4⟩, -⟩ := hw
  set K := ns ++ st.x :: st.new
  set a := lk K (vs ++ c :: nv) with ha
  have w1' : st.x ∉ ns := by
    intro hh; rw [← contains_iff_mem] at hh; rw [hh] at w1; exact absurd w1 (by simp)
  have hc : ∀ {y : ℕ}, (K.contains y = false ∨ y ∈ st.live) → (if y ∈ K then a y else ψ y) = ψ y := by
    intro y hy
    split_ifs with hk
    · have hlv : y ∈ st.live := hy.resolve_left (by rw [contains_iff_mem.mpr hk]; simp)
      rw [h1 y hlv, lk_map hlv]
    · rfl
  refine ⟨fun y => if y ∈ K then a y else ψ y, ?_, ?_, ?_⟩
  · intro y hy
    have : y ∈ K := mem_append_left _ hy
    simp only [ite_eq_left this]
    exact lk_append hl hy
  · have hx : st.x ∈ K := mem_append_right _ mem_cons_self
    simp only [map_cons, ite_eq_left hx]
    congr 1
    · rw [ha, lk_append_right hl w1']; simp [lk]
    · rw [h2]; apply map_congr_left; intro s hs; exact (hc ((w4 s hs).1)).symm
  · intro s hs q hq
    rcases mem_cons.mp hs with rfl | hs
    · simp only [ite_eq_left (w2 q hq).1, ite_eq_left (w2 q hq).2]; exact hcons q hq
    · have := (w4 s hs).2 q hq
      simp only [hc this.1, hc this.2]; exact h3 s hs q hq

/-- the chain of run faces: from face color `f`, ring letters `u` each between the current and the next run face -/
inductive FiveRun (h : Color) : Color → List Color → Color → Prop
  | nil (f : Color) : FiveRun h f [] f
  | cons {f f2 f' c : Color} {u : List Color} : c ≠ f → f2 ≠ h → f2 ≠ f → f2 ≠ c →
      FiveRun h f2 u f' → FiveRun h f (c :: u) f'

theorem fiveRun_idx {h f f' : Color} {u : List Color} (hr : FiveRun h f u f') :
    ∃ F : ℕ → Color, F 0 = f ∧ F u.length = f' ∧ ∀ i (hi : i < u.length),
      u[i] ≠ F i ∧ F (i + 1) ≠ h ∧ F (i + 1) ≠ F i ∧ F (i + 1) ≠ u[i] := by
  induction hr with
  | nil f => exact ⟨fun _ => f, rfl, rfl, fun i hi => absurd hi (by simp)⟩
  | @cons f f2 f' c u hc hf2h hf2f hf2c _ ih =>
    obtain ⟨F, h0, hl, hF⟩ := ih
    refine ⟨fun i => if i = 0 then f else F (i - 1), by simp, by simp [hl], ?_⟩
    intro i hi
    cases i with
    | zero => simp only [getElem_cons_zero]; refine ⟨hc, ?_, ?_, ?_⟩ <;> simp [*]
    | succ i =>
      simp only [length_cons] at hi
      have := hF i (by omega)
      simpa using this

/-- names seen when the end piece begins: the last run face read, the hub, the first run face, for odd runs the ring
face before the run, and the last ring face of the run -/
def names0 (l p : ℕ) : List ℕ := [l + 6, l + 9, l + 8] ++ (if p = 1 then [l + 4] else []) ++ [1]

/-- check of one edge under the labels -/
def edgeOK (l p : ℕ) (steps : List TStep) (lab : ℕ → ℕ × List Color) (ed : ℕ × Color × ℕ) : Bool :=
  let c := ed.2.1
  match lab ed.1, lab ed.2.2 with
  | (0, _), (1, [f, h, f', z]) => decide (p = 1 ∧ f' = f ∧ z = c ∧ h ≠ f ∧ f ≠ z)
  | (1, f :: vs), (1, g :: vt) => decide (vt = vs ∧ c ≠ f ∧ g ≠ vs.headD 0 ∧ g ≠ f ∧ g ≠ c)
  | (1, f :: vs), (2, vt) => decide (vt = f :: vs ++ [c] ∧ c ≠ f)
  | (q + 2, vs), (q' + 3, vt) => decide (q' = q) &&
      match steps[q]? with
      | some st => decide (vs.length = (if q = 0 then names0 l p else (steps[q - 1]?.elim [] TStep.live)).length) &&
          stepOK (if q = 0 then names0 l p else (steps[q - 1]?.elim [] TStep.live)) st vs c vt
      | none => false
  | _, _ => false

/-- everything checked about an extension automaton -/
structure ExtOK (l p : ℕ) (steps : List TStep) (lab : ℕ → ℕ × List Color) (V0 : VA) : Prop where
  edge : ∀ ed ∈ V0.E, edgeOK l p steps lab ed = true
  start : ∀ s ∈ V0.st, if p = 1 then (lab s).1 = 0 else ∃ f h, lab s = (1, [f, h, f]) ∧ f ≠ h
  acc : ∀ s ∈ V0.acc, (lab s).1 = steps.length + 2
  wf : wfS (names0 l p) steps = true

section
variable {l p : ℕ} {steps : List TStep} {lab : ℕ → ℕ × List Color} {V0 : VA} (hE : ExtOK l p steps lab V0)
include hE

/-- the names before step `q` -/
def nmAt (l p : ℕ) (steps : List TStep) (q : ℕ) : List ℕ :=
  if q = 0 then names0 l p else (steps[q - 1]?.elim [] TStep.live)

omit hE in
theorem wf_drop : ∀ (steps : List TStep) (ns : List ℕ), wfS ns steps = true → ∀ q ≤ steps.length,
    wfS (if q = 0 then ns else (steps[q - 1]?.elim [] TStep.live)) (steps.drop q) = true
  | steps, ns, h, 0, _ => by simpa using h
  | st :: r, ns, h, q + 1, hq => by
    simp only [wfS, Bool.and_eq_true] at h
    have := wf_drop r st.live h.2 q (by simpa using hq)
    rcases q with _ | q
    · simpa using this
    · simpa using this

/-- a run through the end piece -/
theorem tail_run : ∀ (w : List Color) (s f q : ℕ), f ∈ V0.acc → Run V0.E s w f → (lab s).1 = q + 2 → q ≤ steps.length →
    TailCol (nmAt l p steps q) (lab s).2 (steps.drop q) w
  | [], s, f, q, hf, hr, hs, hq => by
    have : s = f := hr
    subst this
    have h1 := hE.acc _ hf
    have : q = steps.length := by omega
    subst this
    rw [drop_length]
    exact ⟨lk (nmAt l p steps steps.length) (lab s).2, fun _ _ => rfl, rfl, by simp⟩
  | c :: w, s, f, q, hf, hr, hs, hq => by
    obtain ⟨m, hm, hr⟩ := hr
    have he := hE.edge _ hm
    obtain ⟨ps, vs, hls⟩ : ∃ a b, lab s = (a, b) := ⟨_, _, rfl⟩
    obtain ⟨pm, vm, hlm⟩ : ∃ a b, lab m = (a, b) := ⟨_, _, rfl⟩
    rw [hls] at hs; simp only at hs; subst hs
    simp only [edgeOK, hls, hlm] at he
    match pm, hlm, he with
    | 0, _, he => simp at he
    | 1, _, he => simp at he
    | 2, _, he => simp at he
    | q' + 3, hlm, he =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨rfl, he⟩ := he
      cases hst : steps[q']? with
      | none => rw [hst] at he; simp at he
      | some st =>
        rw [hst] at he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        have hq' : q' < steps.length := by
          by_contra hh; rw [getElem?_eq_none (by omega)] at hst; exact absurd hst (by simp)
        have ih := tail_run w m f (q' + 1) hf hr (by rw [hlm]) hq'
        have hd : steps.drop q' = st :: steps.drop (q' + 1) := by
          rw [drop_eq_getElem_cons hq']
          congr 1
          rw [getElem?_eq_getElem hq'] at hst; exact Option.some.inj hst
        have hwf := wf_drop steps _ hE.wf q' hq
        rw [hd] at hwf ⊢
        rw [hls]
        have hnm : nmAt l p steps (q' + 1) = st.live := by simp [nmAt, hst]
        rw [hnm, hlm] at ih
        exact tail_step he.1.symm hwf he.2 ih

/-- what an accepted word says about the inner faces -/
def ExtW (l p : ℕ) (steps : List TStep) (f : Color) (vs : List Color) (w : List Color) : Prop :=
  ∃ (u : List Color) (r f' : Color) (ws : List Color), w = u ++ r :: ws ∧ FiveRun (vs.headD 0) f u f' ∧ r ≠ f' ∧
    TailCol (names0 l p) (f' :: vs ++ [r]) steps ws

theorem loop_run : ∀ (w : List Color) (s f : ℕ) (g : Color) (vs : List Color), f ∈ V0.acc → Run V0.E s w f →
    lab s = (1, g :: vs) → ExtW l p steps g vs w
  | [], s, f, g, vs, hf, hr, hs => by
    have : s = f := hr
    subst this
    have := hE.acc _ hf
    rw [hs] at this; simp at this
  | c :: w, s, f, g, vs, hf, hr, hs => by
    obtain ⟨m, hm, hr⟩ := hr
    have he := hE.edge _ hm
    obtain ⟨pm, vm, hlm⟩ : ∃ a b, lab m = (a, b) := ⟨_, _, rfl⟩
    simp only [edgeOK, hs, hlm] at he
    match pm, vm, hlm, he with
    | 0, _, _, he => simp at he
    | 1, [], _, he => simp at he
    | 1, g' :: vt, hlm, he =>
      simp only [decide_eq_true_eq] at he
      obtain ⟨rfl, h1, h2, h3, h4⟩ := he
      obtain ⟨u, r, f', ws, rfl, hu, hr', ht⟩ := loop_run w m f g' vt hf hr hlm
      exact ⟨c :: u, r, f', ws, rfl, .cons h1 h2 h3 h4 hu, hr', ht⟩
    | 2, vt, hlm, he =>
      simp only [decide_eq_true_eq] at he
      obtain ⟨rfl, h1⟩ := he
      have := tail_run hE w m f 0 hf hr (by rw [hlm]) (Nat.zero_le _)
      rw [hlm] at this
      exact ⟨[], c, g, w, rfl, .nil _, h1, by simpa [nmAt] using this⟩
    | q' + 3, vt, _, he => simp at he

/-- **Accepted words extend to the inner faces.** -/
theorem acc_sound {w : List Color} (h : V0.Acc w) :
    (p ≠ 1 → ∃ f h, f ≠ h ∧ ExtW l p steps f [h, f] w) ∧
    (p = 1 → ∃ f h z w', w = z :: w' ∧ f ≠ h ∧ f ≠ z ∧ ExtW l p steps f [h, f, z] w') := by
  obtain ⟨s, hs, f, hf, hr⟩ := h
  have h0 := hE.start s hs
  constructor
  · intro hp
    rw [ite_eq_right hp] at h0
    obtain ⟨g, h, hl, hg⟩ := h0
    exact ⟨g, h, hg, loop_run hE w s f g _ hf hr hl⟩
  · intro hp
    rw [ite_eq_left hp] at h0
    match w, hr with
    | [], hr =>
      have : s = f := hr
      subst this
      have := hE.acc _ hf
      omega
    | c :: w, ⟨m, hm, hr⟩ =>
      have he := hE.edge _ hm
      obtain ⟨ps, vs, hls⟩ : ∃ a b, lab s = (a, b) := ⟨_, _, rfl⟩
      obtain ⟨pm, vm, hlm⟩ : ∃ a b, lab m = (a, b) := ⟨_, _, rfl⟩
      rw [hls] at h0; simp only at h0; subst h0
      simp only [edgeOK, hls, hlm] at he
      split at he
      · rename_i f0 h0 f1 z e1 e2
        simp only [decide_eq_true_eq] at he
        obtain ⟨-, rfl, rfl, h2, h3⟩ := he
        simp only [Prod.mk.injEq] at e2
        obtain ⟨rfl, rfl⟩ := e2
        exact ⟨_, _, _, w, rfl, Ne.symm h2, h3, loop_run hE w m f _ _ hf hr hlm⟩
      all_goals simp_all

end

/-! ### From the colors along a word to the configuration -/

theorem good_of {C : Conf} (S : C.Spec) (φ : ℕ → Color) (h : ∀ y < C.m, C.inner y = true → φ (C.face y) ≠ φ (C.face (C.eC y))) :
    C.Good (((range C.nF).map fun x => (φ x).num).take C.k) := by
  have hk := S.k_le
  refine ⟨(range C.nF).map fun x => (φ x).num, by simp, ?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨x, -, rfl⟩ := mem_map.1 hd
    exact num_lt _
  · intro i hi
    rw [length_take] at hi
    exact (FCT.Dred.get_take (by omega)).symm
  · rintro ⟨p, q⟩ hpq -
    obtain ⟨y, hy, e⟩ := mem_map.1 hpq
    rw [mem_filter, mem_range] at hy
    have h1 := h y hy.1 hy.2
    have l1 := S.face_lt y hy.1
    have l2 := S.face_lt _ (S.eC_lt y hy.1)
    have ne : C.face y ≠ C.face (C.eC y) := fun e => h1 (by rw [e])
    have inj : ∀ {a b : Color}, a.num = b.num → a = b := fun {a b} e => by rw [← of_num a, e, of_num]
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rcases Nat.lt_or_gt_of_ne ne with g | g
    · rw [Nat.min_eq_left g.le, Nat.max_eq_right g.le, get_map_range _ l1, get_map_range _ l2]
      exact ⟨g, fun e => h1 (inj e)⟩
    · rw [Nat.min_eq_right g.le, Nat.max_eq_left g.le, get_map_range _ l1, get_map_range _ l2]
      exact ⟨g, fun e => h1 (inj e).symm⟩

namespace Piece

variable {P : Piece}

/-- the ring faces of the piece, in ring order -/
def tailRing (P : Piece) : List ℕ := range' 2 (P.l + 3 - P.a)

/-- the pairs of faces that differ by the run alone -/
def base (P : Piece) : List (ℕ × ℕ) :=
  [(1, P.l + 6), (P.l + 5, P.l + 8), (P.l + 8, P.l + 9), (P.l + 6, P.l + 9)] ++ if P.a = 1 then [(P.l + 4, P.l + 8)] else []

/-- colors of all faces that agree with the word `w` on the ring and pass all comparisons: `F t` for `p t`, `h` for the hub, `ψ` for the
codes of the piece, `W` for the ring -/
structure Colors (P : Piece) (steps : List TStep) (n : ℕ) (w : List Color) (F : ℕ → Color) (h : Color) (ψ W : ℕ → Color) : Prop where
  hub : ∀ t ≤ n, F t ≠ h
  ring : ∀ t ≤ n, W (P.a + t) ≠ F t
  next : ∀ t < n, F (t + 1) ≠ F t ∧ F (t + 1) ≠ W (P.a + t)
  first : P.a = 1 → F 0 ≠ W 0
  pn : ψ (P.l + 6) = F n
  rn : ψ 1 = W (P.a + n)
  hb : ψ (P.l + 9) = h
  p0 : ψ (P.l + 8) = F 0
  r0 : P.a = 1 → ψ (P.l + 4) = W 0
  word : w = (range (P.k n)).map W
  step : ∀ s ∈ steps, ∀ q ∈ s.cons, ψ q.1 ≠ ψ q.2
  tail : ∀ i < P.l + 3 - P.a, W (P.a + n + 1 + i) = ψ (2 + i)

/-- the steps read the ring faces in order, and every edge of the piece is compared in one of them -/
def covers (P : Piece) (steps : List TStep) : Bool :=
  decide (steps.map TStep.x = P.tailRing) && (range P.B).all fun y =>
    let q := (P.f0 y, P.o0 y)
    decide (P.e0 y = y) || P.base.contains q || P.base.contains q.swap ||
      decide (q.1 ≠ P.l + 5 ∧ q.2 ≠ P.l + 5) && steps.any fun s => s.cons.contains q || s.cons.contains q.swap

/-- **Accepted words extend.** -/
theorem good (hP : P.Ok) {steps : List TStep} (hc : P.covers steps = true) {lab : ℕ → ℕ × List Color} {V0 : VA}
    (hE : ExtOK P.l P.a steps lab V0) {n : ℕ} (hn : 1 ≤ n) {w : List Color} (hw : V0.Acc w) (hl : w.length = P.k n) :
    (P.conf n).Good (w.map num) := by
  have ha := hP.a_le
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, all_eq_true, mem_range, Bool.or_eq_true, any_eq_true, contains_iff_mem] at hc
  obtain ⟨hx, hc⟩ := hc
  -- the colors along the word
  obtain ⟨F, h, ψ, W, H⟩ : ∃ F h ψ W, P.Colors steps n w F h ψ W := by
    obtain ⟨g1, g2⟩ := acc_sound hE hw
    have hlen := congrArg length hx
    simp only [length_map, tailRing, length_range'] at hlen
    have key : ∀ (pre : List Color) (f h : Color) (w' : List Color), pre.length = P.a → w = pre ++ w' → f ≠ h → (P.a = 1 → f ≠ pre.headD 0) →
        ExtW P.l P.a steps f (h :: f :: pre) w' →
          ∃ F h ψ W, P.Colors steps n w F h ψ W := by
      intro pre f h w' hp hw' hfh hz ⟨u, r, f', ws, e, hu, hrf, ψ, h1, h2, h3⟩
      obtain ⟨F, i1, i2, i3⟩ := fiveRun_idx hu
      have hws : ws.length = steps.length := by rw [h2, length_map]
      have hun : u.length = n := by
        have := congrArg length hw'
        rw [e] at this
        simp only [length_append, length_cons] at this
        unfold k at hl; omega
      subst hun
      have W0 : ∀ i, w.getD (P.a + i) 0 = (u ++ r :: ws).getD i 0 := by
        intro i
        rw [hw', e, getD_append_right _ _ _ _ (by omega), show P.a + i - pre.length = i by omega]
      have nm : ∀ y ∈ names0 P.l P.a, ψ y = lk (names0 P.l P.a) (f' :: h :: f :: pre ++ [r]) y := h1
      have run : ∀ i < u.length, w.getD (P.a + i) 0 ≠ F i ∧ F (i + 1) ≠ h ∧ F (i + 1) ≠ F i ∧ F (i + 1) ≠ w.getD (P.a + i) 0 := by
        intro i hi
        rw [W0, getD_append _ _ _ _ hi, getD_eq_getElem _ _ hi]; exact i3 i hi
      refine ⟨F, h, ψ, fun i => w.getD i 0, fun t ht => ?_, fun t ht => ?_, fun t ht => (run t ht).2.2, fun h => ?_, ?_, ?_, ?_, ?_, fun h => ?_, ?_, h3,
        fun i hi => ?_⟩
      · obtain _ | t := t
        · rw [i1]; exact hfh
        · exact (run t ht).2.1
      · rcases Nat.lt_or_eq_of_le ht with ht | rfl
        · exact (run t ht).1
        · rw [W0, getD_append_right _ _ _ _ le_rfl, i2]; simpa using hrf
      · rw [i1, hw']
        obtain _ | ⟨z, pre⟩ := pre
        · simp at hp; omega
        · exact hz h
      · rw [nm _ (by simp [names0]), i2]; simp [names0, lk]
      · rw [nm _ (by simp [names0]), W0, getD_append_right _ _ _ _ le_rfl]
        have ha' : P.a = 0 ∨ P.a = 1 := by omega
        rcases ha' with h0 | h0 <;> rw [h0] at hp
        · obtain rfl := length_eq_zero_iff.1 hp; simp [names0, lk, h0]
        · obtain ⟨z, rfl⟩ := length_eq_one_iff.1 hp; simp [names0, lk, h0]
      · rw [nm _ (by simp [names0])]; simp [names0, lk]
      · rw [nm _ (by simp [names0]), i1]; simp [names0, lk]
      · rw [nm _ (by simp [names0, h]), hw']
        obtain _ | ⟨z, pre⟩ := pre
        · simp at hp; omega
        · simp [names0, lk, h]
      · refine ext_getElem (by simp [hl]) fun i g1 g2 => ?_
        simp [getElem?_eq_getElem g1]
      · rw [Nat.add_assoc P.a, Nat.add_assoc P.a, W0, getD_append_right _ _ _ _ (by omega), show u.length + 1 + i - u.length = i + 1 by omega, getD_cons_succ, h2]
        have hi' : i < steps.length := by omega
        have : (steps.map TStep.x)[i]'(by simpa using hi') = 2 + i := by simp [hx, tailRing]
        rw [getElem_map] at this
        rw [getD_eq_getElem _ _ (by simpa using hi'), getElem_map, this]
    by_cases h1 : P.a = 1
    · obtain ⟨f, h, z, w', rfl, e1, e2, e3⟩ := g2 h1
      exact key [z] f h w' h1.symm rfl e1 (fun _ => e2) e3
    · obtain ⟨f, h, e1, e3⟩ := g1 h1
      exact key [] f h w (by simp; omega) rfl e1 (fun h => absurd h h1) e3
  let φ : ℕ → Color := fun x => if x < P.k n then W x else if x < P.p0 n then ψ (x + (P.l + 9) - P.k n) else F (x - P.p0 n)
  have hkp : P.k n + 2 ≤ P.p0 n := by unfold k p0; omega
  have φr : ∀ x < P.k n, φ x = W x := fun x hx => ite_eq_left hx
  have φF : ∀ t, φ (P.p0 n + t) = F t := fun t => by
    simp only [φ]; rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have φh : φ (P.k n) = h := by
    simp only [φ]; rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left, H.hb]
  have φ1 : φ (P.lab n 1) = W (P.a + n) := by rw [lab_rn, φr _ (by unfold k; omega)]
  have φ5 : φ (P.lab n (P.l + 5)) = W P.a := by rw [lab_r1, φr _ (by unfold k; omega)]
  have φc : ∀ c, P.Code c → c ≠ P.l + 5 → φ (P.lab n c) = ψ c := by
    intro c hc c5
    unfold Code at hc
    by_cases c1 : c = 1
    · rw [c1, φ1, H.rn]
    by_cases h6 : c = P.l + 6
    · rw [h6, lab_pn, φF, H.pn]
    by_cases h8 : c = P.l + 8
    · rw [h8, lab_p0, ← Nat.add_zero (P.p0 n), φF, H.p0]
    by_cases h4 : c ≤ P.l + 4
    · by_cases h0 : P.a = 1 ∧ c = P.l + 4
      · have : P.lab n c = 0 := by unfold Piece.lab; rw [ite_eq_right c1, ite_eq_left h4, ite_eq_left h0]
        rw [this, φr _ (by unfold k; omega), h0.2, H.r0 h0.1]
      · have : P.lab n c = P.a + n + 1 + (c - 2) := by unfold Piece.lab; rw [ite_eq_right c1, ite_eq_left h4, ite_eq_right h0]; omega
        rw [this, φr _ (by unfold k; omega), H.tail _ (by omega), show 2 + (c - 2) = c by omega]
    · have : P.lab n c = P.k n + (c - (P.l + 9)) := by
        unfold Piece.lab; rw [ite_eq_right c1, ite_eq_right h4, ite_eq_right c5, ite_eq_right h6, ite_eq_right h8]; omega
      rw [this]; simp only [φ]
      rw [ite_eq_right (by omega), ite_eq_left (by unfold p0 k; omega)]
      congr 1; omega
  have hv : ((range (P.conf n).nF).map fun x => (φ x).num).take (P.conf n).k = w.map num := by
    rw [conf_k, H.word, ← map_take, take_range, Nat.min_eq_left (by change P.k n ≤ P.p0 n + n + 1; omega), map_map]
    exact map_congr_left fun x hx => congrArg num (φr x (mem_range.1 hx))
  rw [← hv]
  refine good_of (spec hP hn) φ fun y hy hin => ?_
  have hy : y < P.B + 9 * n := hy
  have hne := (inner_iff hP hn hy).1 hin
  rw [eC_eq hy, face_eq hy, face_eq (edge_cases hP hn hy).1]
  rcases cases_dart n hy with hb | ⟨t, ht, j, hj, rfl⟩
  · -- an edge of the piece
    obtain ⟨o1, o2⟩ := other hP hn hb
    rw [o1, fS_b n hb]
    have h0 : P.e0 y ≠ y := fun e => hne (by rw [e_in hb (by rw [e]; exact hb), e])
    have cy := hP.code y hb
    have bs : ∀ q ∈ P.base, φ (P.lab n q.1) ≠ φ (P.lab n q.2) := by
      intro q hq
      have k6 : φ (P.lab n (P.l + 6)) = F n := by rw [lab_pn, φF]
      have k8 : φ (P.lab n (P.l + 8)) = F 0 := by rw [lab_p0, ← Nat.add_zero (P.p0 n), φF]
      have k9 : φ (P.lab n (P.l + 9)) = h := by rw [lab_hub, φh]
      simp only [base, mem_append, mem_cons, not_mem_nil, or_false] at hq
      rcases hq with (rfl | rfl | rfl | rfl) | hq
      · rw [φ1, k6]; exact H.ring n le_rfl
      · rw [φ5, k8]; exact H.ring 0 (by omega)
      · rw [k8, k9]; exact H.hub 0 (by omega)
      · rw [k6, k9]; exact H.hub n le_rfl
      · split_ifs at hq with h1
        · obtain rfl := mem_singleton.1 hq
          rw [k8, φc _ (by unfold Code; omega) (by dsimp only; omega), H.r0 h1]; exact (H.first h1).symm
        · simp at hq
    rcases hc y hb with (((e | e) | e) | ⟨⟨c2, c4⟩, s, hs, e⟩)
    · exact absurd e h0
    · exact bs _ e
    · exact (bs _ e).symm
    · rw [φc _ cy c2, φc _ o2 c4]
      rcases e with e | e
      · exact H.step s hs _ e
      · exact (H.step s hs _ e).symm
  · -- an edge of the run
    have LG : ∀ s ≤ n, ∀ i < 4, φ (P.fS n (P.leg n s i)) ≠ φ (P.fS n (P.eS n (P.leg n s i))) := by
      intro s hs i hi
      obtain ⟨-, f1, f2, -⟩ := leg_facts hP hn hs hi
      obtain ⟨-, f3, -⟩ := leg_facts hP hn hs (show 3 - i < 4 by omega)
      rw [f1, f2, f3]
      have r1 := H.ring s hs
      have r2 := H.hub s hs
      have e1 : φ (P.a + s) = W (P.a + s) := φr _ (by unfold k; omega)
      interval_cases i <;> simp only [legF, Nat.sub_zero, Nat.reduceSub] <;> simp only [e1, φh, φF]
      exacts [r1, r2, r2.symm, r1.symm]
    have n1 := H.next t ht
    have e1 : φ (P.a + t) = W (P.a + t) := φr _ (by unfold k; omega)
    have e2 : φ (P.p0 n + t + 1) = F (t + 1) := φF (t + 1)
    have mid : ∀ i j', j < 9 → j' < 9 → P.eS n (P.u t j) = P.u t j' → P.unitF n t j = i → φ i ≠ φ (P.unitF n t j') →
        φ (P.fS n (P.u t j)) ≠ φ (P.fS n (P.eS n (P.u t j))) := by
      intro i j' h1 h2 h3 h4 h5
      rw [h3, fS_u n h1, fS_u n h2, h4]; exact h5
    interval_cases j
    · exact LG (t + 1) ht 2 (by decide)
    · have := LG t ht.le 1 (by decide)
      rwa [show P.leg n t 1 = P.u t 1 from ite_eq_right (by omega)] at this
    · exact mid _ 4 (by decide) (by decide) (eS_u n (by decide)) rfl (by simp only [unitF, e2, φF]; exact n1.1)
    · exact mid _ 7 (by decide) (by decide) (eS_u n (by decide)) rfl (by simp only [unitF, e2, e1]; exact n1.2)
    · exact mid _ 2 (by decide) (by decide) (eS_u n (by decide)) rfl (by simp only [unitF, e2, φF]; exact n1.1.symm)
    · have := LG t ht.le 0 (by decide)
      rwa [show P.leg n t 0 = P.u t 5 from ite_eq_right (by omega)] at this
    · exact LG (t + 1) ht 3 (by decide)
    · exact mid _ 3 (by decide) (by decide) (eS_u n (by decide)) rfl (by simp only [unitF, e2, e1]; exact n1.2.symm)
    · exact absurd (eS_u n (by decide)) hne

end Piece

end Fam

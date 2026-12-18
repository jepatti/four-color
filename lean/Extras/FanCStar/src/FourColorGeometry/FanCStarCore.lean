import FourColorGeometry.FanCStarBits
import FourColorGeometry.StromquistGame

/-!
# The n−4 fan: the closure certificate meets every reduction script

`Acc pre vs κ`: some state `q` has a closed walk through `pre` and then, for each ring edge, the
relation of its value at the edge's color.  `core`: if the values are items of a closed list
`S` whose kinds add up to the root kind, every script that some trace survives is survived by a
trace with such a closed walk.  Induction on the script: a chord replaces two values by a value
dominating their `node`, a merge folds their `edge` into the previous value (or into `pre`).
-/

namespace FourColor
namespace FanCStar

open Color Stromquist

def Item.rel (a : Item) : Color → ℕ
  | c0 => 0
  | c1 => a.r1
  | c2 => a.r2
  | c3 => a.r3

def Val.rel (a : Val) : Color → ℕ
  | c0 => 0
  | c1 => a.r1
  | c2 => a.r2
  | c3 => a.r3

/-- Walk through a list of relations. -/
def RW : List ℕ → ℕ → ℕ → Prop
  | [], a, b => a = b
  | R :: Rs, a, b => ∃ c, rel R a c ∧ RW Rs c b

def Acc (pre : ℕ) (vs : List Item) (κ : List Color) : Prop :=
  ∃ q, RW (pre :: List.zipWith Item.rel vs κ) q q

theorem RW_append : ∀ (L1 L2 : List ℕ) (a b : ℕ), RW (L1 ++ L2) a b ↔ ∃ c, RW L1 a c ∧ RW L2 c b
  | [], L2, a, b => by simp [RW]
  | R :: L1, L2, a, b => by
    simp only [List.cons_append, RW]
    constructor
    · rintro ⟨c, h1, h2⟩
      obtain ⟨e, h3, h4⟩ := (RW_append L1 L2 c b).1 h2
      exact ⟨e, ⟨c, h1, h3⟩, h4⟩
    · rintro ⟨e, ⟨c, h1, h3⟩, h4⟩
      exact ⟨c, h1, (RW_append L1 L2 c b).2 ⟨e, h3, h4⟩⟩

/-- Replace one step of a walk by a walk. -/
theorem RW_mid {α : Type} {P Q : List ℕ} {X : ℕ} {Y : α → List ℕ} {Pr : α → Prop} {a b : ℕ}
    (h : RW (P ++ X :: Q) a b) (hX : ∀ s t, rel X s t → ∃ y, Pr y ∧ RW (Y y) s t) :
    ∃ y, Pr y ∧ RW (P ++ Y y ++ Q) a b := by
  obtain ⟨c, h1, h2⟩ := (RW_append _ _ _ _).1 h
  obtain ⟨e, h3, h4⟩ := h2
  obtain ⟨y, hy, h5⟩ := hX c e h3
  exact ⟨y, hy, (RW_append _ _ _ _).2 ⟨e, (RW_append _ _ _ _).2 ⟨c, h1, h5⟩, h4⟩⟩

/-! ### Domination and the closure -/

theorem domV_spec {y : Item} {x : Val} (h : domV y x = true) :
    y.seg = x.seg ∧ y.seam = x.seam ∧ y.size = x.size ∧
      ∀ d s t, rel (y.rel d) s t → rel (x.rel d) s t := by
  simp only [domV, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, fun d s t hr => ?_⟩
  cases d
  · exact absurd hr (rel_zero s t)
  · exact rel_sub h4 hr
  · exact rel_sub h5 hr
  · exact rel_sub h6 hr

theorem chkOuts_spec {S : List Item} : ∀ (xs : List Val) (hs hs' : List ℕ),
    chkOuts S xs hs = some hs' → ∀ x ∈ xs, ∃ y ∈ S, domV y x = true
  | [], _, _, _, x, hx => by simp at hx
  | _ :: _, [], _, h, _, _ => by simp [chkOuts] at h
  | x0 :: xs, h :: hs, hs', hc, x, hx => by
    simp only [chkOuts] at hc
    split at hc
    · rename_i y hy
      split at hc
      · rename_i hd
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨y, List.mem_of_getElem? hy, hd⟩
        · exact chkOuts_spec xs hs hs' hc x hx
      · simp at hc
    · simp at hc

theorem chkRow_spec {S : List Item} {a : Item} : ∀ (bs : List Item) (hs : List ℕ),
    chkRow S a bs hs = true → ∀ b ∈ bs, ∀ x ∈ combine a b, ∃ y ∈ S, domV y x = true
  | [], _, _, b, hb => by simp at hb
  | b0 :: bs, hs, hc, b, hb => by
    simp only [chkRow] at hc
    split at hc
    · rename_i hs' ho
      rcases List.mem_cons.1 hb with rfl | hb
      · exact chkOuts_spec _ _ _ ho
      · exact chkRow_spec bs hs' hc b hb
    · simp at hc

def Closed (S : List Item) : Prop := ∀ a ∈ S, chkItem S a = true

theorem closed_dom {S : List Item} (hS : Closed S) {a b : Item} (ha : a ∈ S) (hb : b ∈ S)
    {x : Val} (hx : x ∈ combine a b) : ∃ y ∈ S, domV y x = true :=
  chkRow_spec S _ (hS a ha) b hb x hx

theorem chkRange_all (S : List Item) (lo n : ℕ) (h1 : chkRange S 0 lo = true)
    (h2 : chkRange S lo n = true) : chkRange S 0 (lo + n) = true := by
  simp only [chkRange, List.drop_zero, List.all_eq_true] at *
  intro x hx
  rw [List.take_add, List.mem_append] at hx
  rcases hx with hx | hx
  · exact h1 x hx
  · exact h2 x (by simpa using hx)

theorem closed_of_range (S : List Item) (h : chkRange S 0 S.length = true) : Closed S := by
  intro a ha
  simp only [chkRange, List.drop_zero, List.take_length, List.all_eq_true] at h
  exact h a ha

/-! ### The four operations, read back -/

section ops
variable {S : List Item} (hS : Closed S)
include hS

theorem op_node {a b : Item} (ha : a ∈ S) (hb : b ∈ S) (hsa : a.seg = true) (hsb : b.seg = true)
    (hk : a.seam + b.seam ≤ 1) :
    ∃ w ∈ S, w.seg = true ∧ w.seam = a.seam + b.seam ∧ w.size = min WM (a.size + b.size) ∧
      ∀ d s t, rel (w.rel d) s t → ∃ e f u, e + f = d ∧ e + f ≠ 0 ∧
        rel (a.rel e) s u ∧ rel (b.rel f) u t := by
  have hx : nodeV a b (a.seam + b.seam) (min WM (a.size + b.size)) ∈ combine a b := by
    simp [combine, hk, hsa, hsb]
  obtain ⟨w, hw, hd⟩ := closed_dom hS ha hb hx
  obtain ⟨h1, h2, h3, h4⟩ := domV_spec hd
  refine ⟨w, hw, h1, h2, h3, fun d s t hr => ?_⟩
  have hr := h4 d s t hr
  cases d with
  | c0 => exact absurd hr (rel_zero s t)
  | c1 =>
    rcases rel_or hr with h | h <;> obtain ⟨u, hu1, hu2⟩ := prodJ_rel h
    · exact ⟨c2, c3, u, by decide, by decide, hu1, hu2⟩
    · exact ⟨c3, c2, u, by decide, by decide, hu1, hu2⟩
  | c2 =>
    rcases rel_or hr with h | h <;> obtain ⟨u, hu1, hu2⟩ := prodJ_rel h
    · exact ⟨c1, c3, u, by decide, by decide, hu1, hu2⟩
    · exact ⟨c3, c1, u, by decide, by decide, hu1, hu2⟩
  | c3 =>
    rcases rel_or hr with h | h <;> obtain ⟨u, hu1, hu2⟩ := prodJ_rel h
    · exact ⟨c1, c2, u, by decide, by decide, hu1, hu2⟩
    · exact ⟨c2, c1, u, by decide, by decide, hu1, hu2⟩

theorem op_edge {a b : Item} (ha : a ∈ S) (hb : b ∈ S) (hsa : a.seg = true) (hsb : b.seg = true)
    (hk : a.seam + b.seam ≤ 1) :
    ∃ y ∈ S, y.seg = false ∧ y.seam = a.seam + b.seam ∧ y.size = min WM (a.size + b.size) ∧
      ∀ s t, rel y.r1 s t → ∃ d u, rel (a.rel d) s u ∧ rel (b.rel d) u t := by
  have hx : edgeV a b (a.seam + b.seam) (min WM (a.size + b.size)) ∈ combine a b := by
    simp [combine, hk, hsa, hsb]
  obtain ⟨y, hy, hd⟩ := closed_dom hS ha hb hx
  obtain ⟨h1, h2, h3, h4⟩ := domV_spec hd
  refine ⟨y, hy, h1, h2, h3, fun s t hr => ?_⟩
  have hr : rel (edgeV a b _ _).r1 s t := h4 c1 s t hr
  simp only [edgeV] at hr
  rcases rel_or hr with h | h
  · rcases rel_or h with h | h <;> obtain ⟨u, hu1, hu2⟩ := prodJ_rel h
    · exact ⟨c1, u, hu1, hu2⟩
    · exact ⟨c2, u, hu1, hu2⟩
  · obtain ⟨u, hu1, hu2⟩ := prodJ_rel h; exact ⟨c3, u, hu1, hu2⟩

theorem op_rfold {a g : Item} (ha : a ∈ S) (hg : g ∈ S) (hsa : a.seg = true) (hsg : g.seg = false)
    (hk : a.seam + g.seam ≤ 1) :
    ∃ w ∈ S, w.seg = true ∧ w.seam = a.seam + g.seam ∧ w.size = min WM (a.size + g.size) ∧
      ∀ d s t, rel (w.rel d) s t → ∃ u, rel (a.rel d) s u ∧ rel g.r1 u t := by
  have hx : rfoldV a g (a.seam + g.seam) (min WM (a.size + g.size)) ∈ combine a g := by
    simp [combine, hk, hsa, hsg]
  obtain ⟨w, hw, hd⟩ := closed_dom hS ha hg hx
  obtain ⟨h1, h2, h3, h4⟩ := domV_spec hd
  refine ⟨w, hw, h1, h2, h3, fun d s t hr => ?_⟩
  have hr := h4 d s t hr
  cases d with
  | c0 => exact absurd hr (rel_zero s t)
  | c1 => exact prodJ_rel hr
  | c2 => exact prodJ_rel hr
  | c3 => exact prodJ_rel hr

theorem op_mul {g h : Item} (hg : g ∈ S) (hh : h ∈ S) (hsg : g.seg = false) (hsh : h.seg = false)
    (hk : g.seam + h.seam ≤ 1) :
    ∃ z ∈ S, z.seg = false ∧ z.seam = g.seam + h.seam ∧ z.size = min WM (g.size + h.size) ∧
      ∀ s t, rel z.r1 s t → ∃ u, rel g.r1 s u ∧ rel h.r1 u t := by
  have hx : mulV g h (g.seam + h.seam) (min WM (g.size + h.size)) ∈ combine g h := by
    simp [combine, hk, hsg, hsh]
  obtain ⟨z, hz, hd⟩ := closed_dom hS hg hh hx
  obtain ⟨h1, h2, h3, h4⟩ := domV_spec hd
  exact ⟨z, hz, h1, h2, h3, fun s t hr => prodJ_rel (h4 c1 s t hr)⟩

end ops

theorem roots_fix {S : List Item} (hR : rootsB S = true) {a : Item} (ha : a ∈ S)
    (h1 : a.seg = false) (h2 : a.seam = 1) (h3 : WM ≤ a.size) : ∃ q, rel a.r1 q q := by
  have := List.all_eq_true.1 hR a ha
  simp only [h1, h2, Bool.false_or, bne_self_eq_false, decide_eq_true_eq] at this
  have h4 : ¬ a.size < WM := by omega
  simp only [h4, decide_false, Bool.false_or, bne_iff_ne, ne_eq] at this
  obtain ⟨q, -, hq⟩ := fix_of_diag this
  exact ⟨q, hq⟩

/-! ### Steps on traces -/

theorem stepI_app (k : Bool) : ∀ (P x : List Color),
    stepI k P.length (P ++ x) = (stepI k 0 x).map (P ++ ·)
  | [], x => by simp
  | e :: P, x => by
    simp only [List.length_cons, List.cons_append]
    cases k <;> simp [stepI, stepI_app _ P x, Option.map_map, Function.comp_def]

theorem split_at {α : Type} : ∀ (l : List α) (i : ℕ), i < l.length →
    ∃ A x B, l = A ++ x :: B ∧ A.length = i
  | [], _, h => by simp at h
  | x :: l, 0, _ => ⟨[], x, l, rfl, rfl⟩
  | y :: l, i + 1, h => by
    obtain ⟨A, x, B, h1, h2⟩ := split_at l i (by simpa using h)
    exact ⟨y :: A, x, B, by simp [h1], by simp [h2]⟩

/-! ### The induction on scripts -/

/-- The values are items of `S`, the loop `pre` too, and their kinds add up to the root kind. -/
def Good (S : List Item) (pre : Item) (vs : List Item) : Prop :=
  pre ∈ S ∧ pre.seg = false ∧ (∀ v ∈ vs, v ∈ S ∧ v.seg = true) ∧
    pre.seam + (vs.map Item.seam).sum = 1 ∧ WM ≤ pre.size + (vs.map Item.size).sum

section core
variable {S : List Item} (hS : Closed S) (hR : rootsB S = true)
include hS hR

theorem core_nil (pre : Item) (vs : List Item) (hG : Good S pre vs)
    (h0 : ∃ κ0, Tr κ0 ∧ κ0.length = vs.length ∧ runI [] κ0 = true) :
    ∃ κ, κ.length = vs.length ∧ runI [] κ = true ∧ Acc pre.r1 vs κ := by
  obtain ⟨hp, hps, hv, hseam, hsize⟩ := hG
  obtain ⟨κ0, hT, hl, hr⟩ := h0
  simp only [runI, decide_eq_true_eq] at hr
  match vs, hv, hseam, hsize, hl with
  | [], _, hseam, hsize, _ =>
    obtain ⟨q, hq⟩ := roots_fix hR hp hps (by simpa using hseam) (by simpa using hsize)
    exact ⟨[], rfl, by simp [runI], q, q, hq, rfl⟩
  | [a], _, _, _, hl =>
    exfalso
    match κ0, hl with
    | [d], _ =>
      obtain ⟨h1, h2⟩ := hT
      simp only [List.sum_cons, List.sum_nil, add_zero] at h2
      exact h1 (by simp [h2])
  | [a, b], hv, hseam, hsize, _ =>
    obtain ⟨ha, hsa⟩ := hv a (by simp)
    obtain ⟨hb, hsb⟩ := hv b (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hseam hsize
    obtain ⟨y, hy, hys, hyk, hyz, hy4⟩ := op_edge hS ha hb hsa hsb (by omega)
    obtain ⟨z, hz, hzs, hzk, hzz, hz4⟩ := op_mul hS hp hy hps hys (by omega)
    obtain ⟨q, hq⟩ := roots_fix hR hz hzs (by omega) (by simp only [WM] at *; omega)
    obtain ⟨u, hu1, hu2⟩ := hz4 q q hq
    obtain ⟨d, u', hd1, hd2⟩ := hy4 u q hu2
    exact ⟨[d, d], rfl, by simp [runI], q, u, hu1, u', hd1, q, hd2, rfl⟩
  | [a, b, c], hv, hseam, hsize, _ =>
    obtain ⟨ha, hsa⟩ := hv a (by simp)
    obtain ⟨hb, hsb⟩ := hv b (by simp)
    obtain ⟨hc, hsc⟩ := hv c (by simp)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hseam hsize
    obtain ⟨w, hw, hws, hwk, hwz, hw4⟩ := op_node hS ha hb hsa hsb (by omega)
    obtain ⟨y, hy, hys, hyk, hyz, hy4⟩ := op_edge hS hw hc hws hsc (by omega)
    obtain ⟨z, hz, hzs, hzk, hzz, hz4⟩ := op_mul hS hp hy hps hys (by omega)
    obtain ⟨q, hq⟩ := roots_fix hR hz hzs (by omega) (by simp only [WM] at *; omega)
    obtain ⟨u, hu1, hu2⟩ := hz4 q q hq
    obtain ⟨d, u', hd1, hd2⟩ := hy4 u q hu2
    obtain ⟨e, f, u'', -, -, he, hf⟩ := hw4 d u u' hd1
    exact ⟨[e, f, d], rfl, by simp [runI], q, u, hu1, u'', he, u', hf, q, hd2, rfl⟩
  | _ :: _ :: _ :: _ :: _, _, _, _, hl => exfalso; simp only [List.length_cons] at hl; omega

theorem core : ∀ (sc : List (Bool × ℕ)) (pre : Item) (vs : List Item), Good S pre vs →
    (∃ κ0, Tr κ0 ∧ κ0.length = vs.length ∧ runI sc κ0 = true) →
    ∃ κ, κ.length = vs.length ∧ runI sc κ = true ∧ Acc pre.r1 vs κ
  | [], pre, vs, hG, h0 => core_nil hS hR pre vs hG h0
  | (k, i) :: sc, pre, vs, hG, ⟨κ0, hT, hl, hr⟩ => by
    obtain ⟨hp, hps, hv, hseam, hsize⟩ := hG
    simp only [runI] at hr
    split at hr
    swap
    · simp at hr
    rename_i κ0' hst
    obtain ⟨hlt, hl'⟩ := stepI_some_lt k i κ0 κ0' hst
    have hT' := stepI_tr hst hT
    cases k with
    | true =>
      -- chord at `i`
      obtain ⟨A, a, rest, hvs, hA⟩ := split_at vs i (by omega)
      match rest, hvs with
      | [], hvs => subst hvs; simp only [List.length_append, List.length_cons, List.length_nil] at hl; omega
      | b :: B, hvs =>
        subst hvs
        obtain ⟨ha, hsa⟩ := hv a (by simp)
        obtain ⟨hb, hsb⟩ := hv b (by simp)
        simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hseam hsize
        obtain ⟨w, hw, hws, hwk, hwz, hw4⟩ := op_node hS ha hb hsa hsb (by omega)
        have hG' : Good S pre (A ++ w :: B) := by
          refine ⟨hp, hps, fun v hv' => ?_, ?_, ?_⟩
          · simp only [List.mem_append, List.mem_cons] at hv'
            rcases hv' with h | rfl | h
            · exact hv v (by simp [h])
            · exact ⟨hw, hws⟩
            · exact hv v (by simp [h])
          · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
          · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
            simp only [WM] at *; omega
        obtain ⟨κ', hκl, hκr, q, hq⟩ := core sc pre (A ++ w :: B) hG'
          ⟨κ0', hT', by simp at hl ⊢; simp [dl] at hl'; omega, hr⟩
        obtain ⟨K1, d, K2, hκ, hK1⟩ := split_at κ' i (by simp at hκl; omega)
        subst hκ
        rw [List.zipWith_append (by omega), List.zipWith_cons_cons] at hq
        have hq' : RW (pre.r1 :: List.zipWith Item.rel A K1 ++
            Item.rel w d :: List.zipWith Item.rel B K2) q q := by simpa using hq
        obtain ⟨⟨e, f⟩, ⟨hef, hef0⟩, hW⟩ := RW_mid (Y := fun y : Color × Color => [a.rel y.1, b.rel y.2])
          (Pr := fun y : Color × Color => y.1 + y.2 = d ∧ y.1 + y.2 ≠ 0) hq' (by
            intro s t hst'
            obtain ⟨e, f, u, h1, h2, h3, h4⟩ := hw4 d s t hst'
            exact ⟨(e, f), ⟨h1, h2⟩, u, h3, t, h4, rfl⟩)
        refine ⟨K1 ++ e :: f :: K2, by simp at hκl ⊢; omega, ?_, q, ?_⟩
        · simp only [runI]
          rw [← hK1, stepI_app]
          have hd0 : d ≠ 0 := hef ▸ hef0
          simp only [stepI, hef, hd0, if_false, Option.map_some]
          exact hκr
        · rw [List.zipWith_append (by omega)]
          simpa using hW
    | false =>
      cases i with
      | zero =>
        match vs, hl with
        | a :: b :: B, hl =>
          obtain ⟨ha, hsa⟩ := hv a (by simp)
          obtain ⟨hb, hsb⟩ := hv b (by simp)
          simp only [List.map_cons, List.sum_cons] at hseam hsize
          obtain ⟨y, hy, hys, hyk, hyz, hy4⟩ := op_edge hS ha hb hsa hsb (by omega)
          obtain ⟨z, hz, hzs, hzk, hzz, hz4⟩ := op_mul hS hp hy hps hys (by omega)
          have hG' : Good S z B := by
            refine ⟨hz, hzs, fun v hv' => hv v (by simp [hv']), by omega, ?_⟩
            simp only [WM] at *; omega
          obtain ⟨κ', hκl, hκr, q, hq⟩ := core sc z B hG'
            ⟨κ0', hT', by simp at hl; simp [dl] at hl'; omega, hr⟩
          obtain ⟨d, -, hW⟩ := RW_mid (P := []) (Y := fun d : Color => [pre.r1, a.rel d, b.rel d])
            (Pr := fun _ => True) hq (by
              intro s t hst'
              obtain ⟨u, h1, h2⟩ := hz4 s t hst'
              obtain ⟨d, u', h3, h4⟩ := hy4 u t h2
              exact ⟨d, trivial, u, h1, u', h3, t, h4, rfl⟩)
          refine ⟨d :: d :: κ', by simp [hκl], ?_, q, by simpa using hW⟩
          simp only [runI, stepI, if_true]
          exact hκr
        | [], hl => simp only [List.length_nil] at hl; omega
        | [_], hl => simp only [List.length_cons, List.length_nil] at hl; omega
      | succ j =>
        obtain ⟨A, c, rest, hvs, hA⟩ := split_at vs j (by omega)
        match rest, hvs with
        | [], hvs => subst hvs; simp only [List.length_append, List.length_cons, List.length_nil] at hl; omega
        | [_], hvs => subst hvs; simp only [List.length_append, List.length_cons, List.length_nil] at hl; omega
        | a :: b :: B, hvs =>
          subst hvs
          obtain ⟨hc, hsc⟩ := hv c (by simp)
          obtain ⟨ha, hsa⟩ := hv a (by simp)
          obtain ⟨hb, hsb⟩ := hv b (by simp)
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hseam hsize
          obtain ⟨y, hy, hys, hyk, hyz, hy4⟩ := op_edge hS ha hb hsa hsb (by omega)
          obtain ⟨w, hw, hws, hwk, hwz, hw4⟩ := op_rfold hS hc hy hsc hys (by omega)
          have hG' : Good S pre (A ++ w :: B) := by
            refine ⟨hp, hps, fun v hv' => ?_, ?_, ?_⟩
            · simp only [List.mem_append, List.mem_cons] at hv'
              rcases hv' with h | rfl | h
              · exact hv v (by simp [h])
              · exact ⟨hw, hws⟩
              · exact hv v (by simp [h])
            · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
            · simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
              simp only [WM] at *; omega
          obtain ⟨κ', hκl, hκr, q, hq⟩ := core sc pre (A ++ w :: B) hG'
            ⟨κ0', hT', by simp at hl ⊢; simp [dl] at hl'; omega, hr⟩
          obtain ⟨K1, d', K2, hκ, hK1⟩ := split_at κ' j (by simp at hκl; omega)
          subst hκ
          rw [List.zipWith_append (by omega), List.zipWith_cons_cons] at hq
          have hq' : RW (pre.r1 :: List.zipWith Item.rel A K1 ++
              Item.rel w d' :: List.zipWith Item.rel B K2) q q := by simpa using hq
          obtain ⟨d, -, hW⟩ := RW_mid (Y := fun d : Color => [c.rel d', a.rel d, b.rel d])
            (Pr := fun _ => True) hq' (by
              intro s t hst'
              obtain ⟨u, h1, h2⟩ := hw4 d' s t hst'
              obtain ⟨d, u', h3, h4⟩ := hy4 u t h2
              exact ⟨d, trivial, u, h1, u', h3, t, h4, rfl⟩)
          refine ⟨K1 ++ d' :: d :: d :: K2, by simp at hκl ⊢; omega, ?_, q, ?_⟩
          · simp only [runI]
            have : K1 ++ d' :: d :: d :: K2 = (K1 ++ [d']) ++ d :: d :: K2 := by simp
            rw [this, show j + 1 = (K1 ++ [d']).length by simp [hK1], stepI_app]
            simp only [stepI, if_true, Option.map_some]
            simpa using hκr
          · rw [List.zipWith_append (by omega)]
            simpa using hW

end core

end FanCStar
end FourColor

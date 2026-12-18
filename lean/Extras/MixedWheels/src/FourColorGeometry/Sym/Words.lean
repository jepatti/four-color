import FourColorGeometry.Sym.Hint

/-!
# From trace automata back to ring words

A ring-word automaton `V` reads the colors round the ring (first color `c0`). Its trace automaton reads the
edge trace `trace u` of the word. Two locally checkable conditions link them:
* `FwdOK`: every proper word accepted by `V` has its trace accepted by `W` (used for a family);
* `BwdOK`: every trace accepted by `G` is the trace of a word accepted by `V` (used for the target).
With a Kempe-step theorem between `W` and `G` this gives a statement purely about ring colorings.
-/

namespace FourColor.Sym

open FourColor Color

/-- a ring-word automaton: edges, start states, accepting states -/
structure VA where
  E : Edges
  st : List ℕ
  acc : List ℕ

def VA.Acc (V : VA) (u : List Color) : Prop := ∃ s ∈ V.st, ∃ f ∈ V.acc, Run V.E s u f

/-- consecutive colors differ, starting from `c` -/
def Chain (c : Color) : List Color → Prop
  | [] => True
  | d :: l => c ≠ d ∧ Chain d l

/-- `tab` lists `(v, c, p)`: after reading a prefix ending in color `c`, `V` in state `v` corresponds to `W` in `p` -/
def FwdOK (V : VA) (W : Edges) (Ws : List ℕ) (Wf : ℕ) (tab : List (ℕ × Color × ℕ)) : Prop :=
  (∀ s ∈ V.st, ∀ e ∈ V.E, e.1 = s → e.2.1 = c0 → ∃ p ∈ Ws, (e.2.2, c0, p) ∈ tab) ∧
  (∀ t ∈ tab, ∀ e ∈ V.E, e.1 = t.1 → e.2.1 ≠ t.2.1 →
    ∃ t2 ∈ tab, t2.1 = e.2.2 ∧ t2.2.1 = e.2.1 ∧ (t.2.2, t.2.1 + e.2.1, t2.2.2) ∈ W) ∧
  (∀ t ∈ tab, t.1 ∈ V.acc → t.2.1 ≠ c0 → (t.2.2, t.2.1, Wf) ∈ W)

instance (V : VA) (W : Edges) (Ws : List ℕ) (Wf : ℕ) (tab : List (ℕ × Color × ℕ)) :
    Decidable (FwdOK V W Ws Wf tab) := by unfold FwdOK; infer_instance

theorem fwd_run {V : VA} {W : Edges} {Ws : List ℕ} {Wf : ℕ} {tab : List (ℕ × Color × ℕ)}
    (h : FwdOK V W Ws Wf tab) {f : ℕ} (hf : f ∈ V.acc) :
    ∀ (l : List Color) (c : Color) (v p : ℕ), (v, c, p) ∈ tab → Chain c l → Run V.E v l f →
      l.getLastD c ≠ c0 → Run W p (pairmap (· + ·) c (l ++ [c0])) Wf
  | [], c, v, p, ht, _, hr, hl => by
    have hv : v = f := hr
    subst hv
    have := h.2.2 _ ht hf hl
    simp only [List.nil_append, pairmap]
    exact ⟨Wf, by simpa using this, rfl⟩
  | d :: l, c, v, p, ht, hc, hr, hl => by
    obtain ⟨m, hm, hr'⟩ := hr
    obtain ⟨t2, ht2, h1, h2, h3⟩ := h.2.1 _ ht (v, d, m) hm rfl (fun e => hc.1 e.symm)
    obtain ⟨m', d', p2⟩ := t2
    simp only at h1 h2 h3
    subst h1; subst h2
    have hl' : l.getLastD d' ≠ c0 := by
      cases l with
      | nil => simpa using hl
      | cons x l => simpa [List.getLastD] using hl
    have ih := fwd_run h hf l d' m' p2 ht2 hc.2 hr' hl'
    exact ⟨p2, h3, ih⟩

/-- **Words to traces.** A proper word accepted by `V` has its trace accepted by `W`. -/
theorem fwd {V : VA} {W : Edges} {Ws : List ℕ} {Wf : ℕ} {tab : List (ℕ × Color × ℕ)}
    (h : FwdOK V W Ws Wf tab) {l : List Color} (hacc : V.Acc (c0 :: l)) (hc : Chain c0 l)
    (hl : l.getLastD c0 ≠ c0) : ∃ p ∈ Ws, Run W p (trace (c0 :: l)) Wf := by
  obtain ⟨s, hs, f, hf, m, hm, hr⟩ := hacc
  obtain ⟨p, hp, ht⟩ := h.1 s hs (s, c0, m) hm rfl rfl
  refine ⟨p, hp, ?_⟩
  rw [trace_cons]
  exact fwd_run h hf l c0 m p ht hc hr hl

/-- `tab` lists `(p, v, c)`: the state `p` of the trace automaton stands for `V` in state `v` after color `c` -/
def BwdOK (V : VA) (G : Edges) (Gs : List ℕ) (Gf : ℕ) (tab : List (ℕ × ℕ × Color)) : Prop :=
  (∀ p ∈ Gs, ∃ t ∈ tab, t.1 = p ∧ t.2.2 = c0 ∧ ∃ s ∈ V.st, (s, c0, t.2.1) ∈ V.E) ∧
  (∀ e ∈ G, ∀ t ∈ tab, t.1 = e.1 →
    if e.2.2 = Gf then t.2.1 ∈ V.acc ∧ e.2.1 = t.2.2
    else ∃ t2 ∈ tab, t2.1 = e.2.2 ∧ t2.2.2 = t.2.2 + e.2.1 ∧ (t.2.1, t2.2.2, t2.2.1) ∈ V.E) ∧
  (∀ e ∈ G, e.1 ≠ Gf)

instance (V : VA) (G : Edges) (Gs : List ℕ) (Gf : ℕ) (tab : List (ℕ × ℕ × Color)) :
    Decidable (BwdOK V G Gs Gf tab) := by unfold BwdOK; infer_instance

theorem bwd_run {V : VA} {G : Edges} {Gs : List ℕ} {Gf : ℕ} {tab : List (ℕ × ℕ × Color)}
    (h : BwdOK V G Gs Gf tab) :
    ∀ (et : List Color) (p v : ℕ) (c : Color), (p, v, c) ∈ tab → et ≠ [] → Run G p et Gf →
      ∃ l f, f ∈ V.acc ∧ Run V.E v l f ∧ pairmap (· + ·) c (l ++ [c0]) = et
  | [], _, _, _, _, hne, _ => absurd rfl hne
  | x :: et, p, v, c, ht, _, hr => by
    obtain ⟨p2, he, hr'⟩ := hr
    have k := h.2.1 _ he _ ht rfl
    by_cases hp2 : p2 = Gf
    · subst hp2
      simp only [ite_true] at k
      have het : et = [] := by
        cases et with
        | nil => rfl
        | cons y et =>
          obtain ⟨p3, he3, -⟩ := hr'
          exact absurd rfl (h.2.2 _ he3)
      subst het
      refine ⟨[], v, k.1, rfl, ?_⟩
      have : x = c := k.2
      subst this
      simp [pairmap]
    · simp only [hp2, ite_false] at k
      obtain ⟨t2, ht2, h1, h2, h3⟩ := k
      obtain ⟨p2', v2, d⟩ := t2
      simp only at h1 h2 h3
      subst h1
      have hne : et ≠ [] := by
        rintro rfl
        exact hp2 hr'
      obtain ⟨l, f, hf, hrl, hpm⟩ := bwd_run h et p2' v2 d ht2 hne hr'
      refine ⟨d :: l, f, hf, ⟨v2, h3, hrl⟩, ?_⟩
      have hx : c + d = x := by rw [h2]; cases c <;> cases x <;> rfl
      simp only [List.cons_append, pairmap, hpm, hx]

/-- **Traces to words.** A trace accepted by `G` is the trace of a word accepted by `V`. -/
theorem bwd {V : VA} {G : Edges} {Gs : List ℕ} {Gf : ℕ} {tab : List (ℕ × ℕ × Color)}
    (h : BwdOK V G Gs Gf tab) {et : List Color} {p : ℕ} (hp : p ∈ Gs) (hne : et ≠ []) (hr : Run G p et Gf) :
    ∃ l, V.Acc (c0 :: l) ∧ trace (c0 :: l) = et := by
  obtain ⟨t, ht, rfl, hc, s, hs, hE⟩ := h.1 p hp
  obtain ⟨p', v, c⟩ := t
  simp only at hc hE hr
  subst hc
  obtain ⟨l, f, hf, hrl, hpm⟩ := bwd_run h et p' v c0 ht hne hr
  exact ⟨l, ⟨s, hs, f, hf, v, hE, hrl⟩, by rw [trace_cons]; exact hpm⟩

/-! ### Bit-row automaton to edge list -/

open Fast Hint in
/-- every pair of the row automaton `Gl` is an edge of the list `GE` -/
def RowsOK (N : ℕ) (Gl : Color → LRel) (GE : Edges) : Prop :=
  ∀ c ∈ [c0, c1, c2, c3], ∀ r ∈ Gl c, r.2.1 < 2 ^ N ∧
    ∀ j ∈ List.range N, r.2.1.testBit j = true → (r.1, c, j) ∈ GE

open Fast Hint in
instance (N : ℕ) (Gl : Color → LRel) (GE : Edges) : Decidable (RowsOK N Gl GE) := by
  unfold RowsOK; infer_instance

open Fast Hint in
theorem run_of_runG {N : ℕ} {Gl : Color → LRel} {GE : Edges} (h : RowsOK N Gl GE) :
    ∀ (et : List Color) (p q : ℕ), RunG (toGA Gl) p et q → Run GE p et q
  | [], _, _, hr => hr
  | c :: et, p, q, hr => by
    obtain ⟨m, ⟨r, hr1, rfl, hb⟩, hr'⟩ := hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr1
    have hc : c ∈ [c0, c1, c2, c3] := by cases c <;> simp
    obtain ⟨hlt, hall⟩ := h c hc a ha
    have hm : m < N := by
      by_contra hge
      have : a.2.1 < 2 ^ m := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow this] at hb
      exact absurd hb (by decide)
    exact ⟨m, hall m (List.mem_range.2 hm) hb, run_of_runG h et m q hr'⟩

/-! ### Bool versions for the kernel -/

theorem nbeq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem ceq_iff {a b : Color} : Hint.ceq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [Hint.ceq]

def edgeB (E : Edges) (a : ℕ) (c : Color) (b : ℕ) : Bool :=
  E.any fun e => Nat.beq e.1 a && (Hint.ceq e.2.1 c && Nat.beq e.2.2 b)

theorem edgeB_iff {E : Edges} {a b : ℕ} {c : Color} : edgeB E a c b = true ↔ (a, c, b) ∈ E := by
  unfold edgeB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a', c', b'⟩, he, h⟩
    simp only [Bool.and_eq_true, nbeq_iff, ceq_iff] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact he
  · intro h; exact ⟨_, h, by simp [nbeq_iff.2, ceq_iff.2]⟩

open Fast Hint in
def rowsOKB (N : ℕ) (Gl : Color → LRel) (GE : Edges) : Bool :=
  [c0, c1, c2, c3].all fun c => (Gl c).all fun r => Nat.blt r.2.1 (2 ^ N) &&
    (List.range N).all fun j => !r.2.1.testBit j || edgeB GE r.1 c j

open Fast Hint in
theorem rowsOK_of {N : ℕ} {Gl : Color → LRel} {GE : Edges} (h : rowsOKB N Gl GE = true) : RowsOK N Gl GE := by
  intro c hc r hr
  have k := List.all_eq_true.1 (List.all_eq_true.1 h c hc) r hr
  simp only [Bool.and_eq_true] at k
  refine ⟨by have := k.1; rw [Nat.blt_eq] at this; exact this, ?_⟩
  intro j hj hb
  have k2 := List.all_eq_true.1 k.2 j hj
  rw [hb] at k2
  exact edgeB_iff.1 (by simpa using k2)

def bwdB (V : VA) (G : Edges) (Gs : List ℕ) (Gf : ℕ) (tab : List (ℕ × ℕ × Color)) : Bool :=
  (Gs.all fun p => tab.any fun t => Nat.beq t.1 p && (Hint.ceq t.2.2 c0 &&
    V.st.any fun s => edgeB V.E s c0 t.2.1)) &&
  (G.all fun e => tab.all fun t => !(Nat.beq t.1 e.1) ||
    (bif Nat.beq e.2.2 Gf then (V.acc.any fun f => Nat.beq f t.2.1) && Hint.ceq e.2.1 t.2.2
     else tab.any fun t2 => Nat.beq t2.1 e.2.2 && (Hint.ceq t2.2.2 (t.2.2 + e.2.1) &&
       edgeB V.E t.2.1 t2.2.2 t2.2.1))) &&
  (G.all fun e => !(Nat.beq e.1 Gf))

theorem bwdOK_of {V : VA} {G : Edges} {Gs : List ℕ} {Gf : ℕ} {tab : List (ℕ × ℕ × Color)}
    (h : bwdB V G Gs Gf tab = true) : BwdOK V G Gs Gf tab := by
  unfold bwdB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨t, ht, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 h1 p hp)
    simp only [Bool.and_eq_true, nbeq_iff, ceq_iff, List.any_eq_true] at k
    obtain ⟨k1, k2, s, hs, k3⟩ := k
    exact ⟨t, ht, k1, k2, s, hs, edgeB_iff.1 k3⟩
  · intro e he t ht hte
    have k := List.all_eq_true.1 (List.all_eq_true.1 h2 e he) t ht
    rw [nbeq_iff.2 hte] at k
    simp only [Bool.not_true, Bool.false_or] at k
    by_cases hf : e.2.2 = Gf
    · rw [nbeq_iff.2 hf] at k
      simp only [cond_true, Bool.and_eq_true, List.any_eq_true, nbeq_iff, ceq_iff] at k
      obtain ⟨⟨f, hfa, rfl⟩, k2⟩ := k
      simp only [hf, ite_true]
      exact ⟨hfa, k2⟩
    · have hf' : Nat.beq e.2.2 Gf = false := by
        cases hb : Nat.beq e.2.2 Gf with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hf
      rw [hf'] at k
      simp only [cond_false, Bool.and_eq_true, List.any_eq_true, nbeq_iff, ceq_iff] at k
      obtain ⟨t2, ht2, k1, k2, k3⟩ := k
      simp only [hf, ite_false]
      exact ⟨t2, ht2, k1, k2, edgeB_iff.1 k3⟩
  · intro e he hf
    have k := List.all_eq_true.1 h3 e he
    rw [nbeq_iff.2 hf] at k
    exact absurd k (by decide)

end FourColor.Sym

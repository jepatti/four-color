import FourColorGeometry.Sym.Sparse
import FourColorGeometry.Sym.Levels

/-!
# Joining sparse Kempe certificates at scale: tree-based simulation checkers

For a family proof with thousands of classes the list-based `FwdOK`/`BwdOK`/`InclU` checks are quadratic. Here:

* edge trees: an automaton's edges stored in a search tree `ST`, forward (`edgesOf`, key `4*v + color`, columns =
  successors) or reverse (`redgesOf`, key `4*v' + color`, columns = predecessors);
* `Orc`: Boolean oracles for the edges, accepting and start states of a list of automata, with soundness;
* `ckBwd` / `bwdT`: every trace accepted by a sparse trace automaton `G` (as used by `Sparse.Check`) is the trace of a
  word accepted by one of the automata (table: `G`-state -> list of (component, state, last color));
* `ckSim` / `simB`: a quotient table from a big shared automaton `K` (reverse tree) with accepting set `A` to a small
  automaton, checked backward along `K`'s reverse edges, so only states that can reach `A` are ever visited;
* `ckIncl` / `inclT`: `InclU` with oracles (cover of a small automaton by a list of big ones);
* `coclosure_levelsP`: the level assembly with the landing given directly as "some lower class accepts".
All tables are untrusted hints.
-/

set_option linter.all false

namespace FourColor.Sym.Quot

open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse
open FourColor.Sym.Hint (ceq)

/-! ### color codes -/

def cn : Color → ℕ
  | c0 => 0 | c1 => 1 | c2 => 2 | c3 => 3

def ofn (n : ℕ) : Color :=
  bif Nat.beq (n % 4) 0 then c0 else bif Nat.beq (n % 4) 1 then c1 else bif Nat.beq (n % 4) 2 then c2 else c3

theorem cn_ofn (n : ℕ) : cn (ofn n) = n % 4 := by
  have h : n % 4 < 4 := Nat.mod_lt n (by decide)
  obtain h | h | h | h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  all_goals simp [ofn, h, cn]

theorem ofn_key (v : ℕ) (c : Color) : ofn (4 * v + cn c) = c := by
  cases c <;> simp [ofn, cn, Nat.add_mod]

theorem key_div (v : ℕ) (c : Color) : (4 * v + cn c) / 4 = v := by
  cases c <;> simp [cn] <;> omega

theorem key_eq {k v : ℕ} {c : Color} (h1 : ofn k = c) (h2 : k / 4 = v) : k = 4 * v + cn c := by
  have := cn_ofn k
  rw [h1] at this
  omega

theorem ceq_iff {a b : Color} : ceq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [ceq]

theorem nbeq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

/-! ### edge trees -/

/-- forward edge tree: row `4*v + color` lists the successors -/
def edgesOf (T : ST) : Edges := T.rows.flatMap fun a => a.2.map fun v' => (a.1 / 4, ofn a.1, v')

/-- reverse edge tree: row `4*v' + color` lists the predecessors -/
def redgesOf (T : ST) : Edges := T.rows.flatMap fun a => a.2.map fun v => (v, ofn a.1, a.1 / 4)

theorem mem_edges {T : ST} {v v' : ℕ} {c : Color} (h : v' ∈ T.cols (4 * v + cn c)) : (v, c, v') ∈ edgesOf T := by
  obtain ⟨cs, h1, h2⟩ := ST.mem_rows_of_cols h
  refine List.mem_flatMap.2 ⟨_, h1, List.mem_map.2 ⟨v', h2, ?_⟩⟩
  simp [ofn_key, key_div]

theorem mem_redges {T : ST} {v v' : ℕ} {c : Color} (h : v ∈ T.cols (4 * v' + cn c)) : (v, c, v') ∈ redgesOf T := by
  obtain ⟨cs, h1, h2⟩ := ST.mem_rows_of_cols h
  refine List.mem_flatMap.2 ⟨_, h1, List.mem_map.2 ⟨v, h2, ?_⟩⟩
  simp [ofn_key, key_div]

/-- search-tree invariant (needed only where a check must see EVERY row of a tree) -/
def wf : ST → Bool
  | .nil => true
  | .leaf _ _ => true
  | .node p l r => (l.rows.all fun a => Nat.blt a.1 p) && (r.rows.all fun a => Nat.ble p a.1) && wf l && wf r

theorem cols_of_rows : ∀ {t : ST}, wf t = true → ∀ {k j : ℕ} {cs : List ℕ}, (k, cs) ∈ t.rows → j ∈ cs → j ∈ t.cols k
  | .nil, _, _, _, _, h, _ => by simp [ST.rows] at h
  | .leaf i cs', _, k, j, cs, h, hj => by
    simp only [ST.rows, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [ST.cols, Nat.beq_refl, hj]
  | .node p l r, hw, k, j, cs, h, hj => by
    simp only [wf, Bool.and_eq_true, List.all_eq_true] at hw
    obtain ⟨⟨⟨hl, hr⟩, hwl⟩, hwr⟩ := hw
    simp only [ST.rows, List.mem_append] at h
    unfold ST.cols
    rcases h with h | h
    · have := hl _ h
      simp only at this
      rw [this]; simp only [if_true]
      exact cols_of_rows hwl h hj
    · have := hr _ h
      simp only [Nat.ble_eq] at this
      have hb : Nat.blt k p = false := by
        cases hb : Nat.blt k p with
        | false => rfl
        | true => simp only [Nat.blt_eq] at hb; omega
      rw [hb]; simp only [Bool.false_eq_true, if_false]
      exact cols_of_rows hwr h hj

theorem redges_cols {T : ST} (hw : wf T = true) {v v' : ℕ} {c : Color} (h : (v, c, v') ∈ redgesOf T) :
    v ∈ T.cols (4 * v' + cn c) := by
  obtain ⟨a, ha, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨x, hx, he⟩ := List.mem_map.1 h2
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, h3, h4⟩ := he
  obtain ⟨k, cs⟩ := a
  simp only at h3 h4 hx
  rw [← key_eq h3 h4]
  exact cols_of_rows hw ha hx

theorem mem_rows_of_mem {t : ST} {k j : ℕ} (h : Mem t.br k j) : ∃ cs, (k, cs) ∈ t.rows ∧ j ∈ cs := by
  obtain ⟨e, he, rfl, hb⟩ := h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
  exact ⟨a.2, ha, testBit_mk.1 hb⟩

/-! ### oracles for a list of automata -/

structure Orc (Bs : List VA) where
  eo : ℕ → ℕ → Color → ℕ → Bool
  ao : ℕ → ℕ → Bool
  so : ℕ → ℕ → Bool
  sto : ℕ → ℕ → Bool
  hE : ∀ i v c v', eo i v c v' = true → (v, c, v') ∈ (Bs.getD i VA.empty).E
  hA : ∀ i v, ao i v = true → v ∈ (Bs.getD i VA.empty).acc
  hS : ∀ i v, so i v = true → ∃ s ∈ (Bs.getD i VA.empty).st, (s, c0, v) ∈ (Bs.getD i VA.empty).E
  hSt : ∀ i v, sto i v = true → v ∈ (Bs.getD i VA.empty).st

/-! ### traces of a sparse automaton back to words -/

/-- table codes: `x = 32 * state + 4 * component + color` (component < 8) -/
def ci (x : ℕ) : ℕ := (x / 4) % 8
def vi (x : ℕ) : ℕ := x / 32

def ckBwd {Bs : List VA} (O : Orc Bs) (G : Color → ST) (Gs : List ℕ) (Gf : ℕ) (tab : ST) : Bool :=
  (Gs.all fun p => (tab.cols p).any fun x => ceq (ofn x) c0 && O.so (ci x) (vi x)) &&
  ([c0, c1, c2, c3].all fun e => (G e).rows.all fun a => !(Nat.beq a.1 Gf) && a.2.all fun p' =>
    (tab.cols a.1).all fun x =>
      bif Nat.beq p' Gf then O.ao (ci x) (vi x) && ceq e (ofn x)
      else (tab.cols p').any fun x2 =>
        Nat.beq (ci x2) (ci x) && ceq (ofn x + ofn x2) e && O.eo (ci x) (vi x) (ofn x2) (vi x2))

theorem bwdT_run {Bs : List VA} {O : Orc Bs} {G : Color → ST} {Gs : List ℕ} {Gf : ℕ} {tab : ST}
    (h : ckBwd O G Gs Gf tab = true) :
    ∀ (et : List Color) (p x : ℕ), x ∈ tab.cols p → et ≠ [] → RunG (toGA G) p et Gf →
      ∃ l f, f ∈ (Bs.getD (ci x) VA.empty).acc ∧ Run (Bs.getD (ci x) VA.empty).E (vi x) l f ∧
        pairmap (· + ·) (ofn x) (l ++ [c0]) = et
  | [], _, _, _, hne, _ => absurd rfl hne
  | e :: et, p, x, hx, _, hr => by
    have h0 := h
    unfold ckBwd at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, h2⟩ := h
    have hrow : ∀ (e : Color) (a : ℕ × List ℕ), a ∈ (G e).rows →
        (!(Nat.beq a.1 Gf) && a.2.all fun p' => (tab.cols a.1).all fun x =>
          bif Nat.beq p' Gf then O.ao (ci x) (vi x) && ceq e (ofn x)
          else (tab.cols p').any fun x2 =>
            Nat.beq (ci x2) (ci x) && ceq (ofn x + ofn x2) e && O.eo (ci x) (vi x) (ofn x2) (vi x2)) = true := by
      intro e a ha
      have he : e ∈ [c0, c1, c2, c3] := by cases e <;> simp
      exact List.all_eq_true.1 (List.all_eq_true.1 h2 e he) a ha
    obtain ⟨p2, hm, hr'⟩ := hr
    obtain ⟨cs, hcs, hp2⟩ := mem_rows_of_mem hm
    have k := hrow e _ hcs
    simp only [Bool.and_eq_true] at k
    have k2 := List.all_eq_true.1 (List.all_eq_true.1 k.2 p2 hp2) x hx
    by_cases hg : p2 = Gf
    · subst hg
      rw [Nat.beq_refl] at k2
      simp only [cond_true, Bool.and_eq_true] at k2
      have het : et = [] := by
        cases et with
        | nil => rfl
        | cons y et =>
          obtain ⟨p3, hm3, -⟩ := hr'
          obtain ⟨cs3, hcs3, -⟩ := mem_rows_of_mem hm3
          have k3 := hrow y _ hcs3
          simp only [Bool.and_eq_true, Nat.beq_refl, Bool.not_true] at k3
          exact absurd k3.1 (by decide)
      subst het
      refine ⟨[], vi x, O.hA _ _ k2.1, rfl, ?_⟩
      have : e = ofn x := ceq_iff.1 k2.2
      subst this
      simp [pairmap]
    · have hb : Nat.beq p2 Gf = false := by
        cases hb : Nat.beq p2 Gf with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hg
      rw [hb] at k2
      simp only [cond_false, List.any_eq_true, Bool.and_eq_true] at k2
      obtain ⟨x2, hx2, ⟨hci, hcol⟩, hedge⟩ := k2
      have hci : ci x2 = ci x := nbeq_iff.1 hci
      have hcol : ofn x + ofn x2 = e := ceq_iff.1 hcol
      have hne : et ≠ [] := by
        rintro rfl
        exact hg hr'
      obtain ⟨l, f, hf, hrl, hpm⟩ := bwdT_run h0 et p2 x2 hx2 hne hr'
      rw [hci] at hf hrl
      refine ⟨ofn x2 :: l, f, hf, ⟨vi x2, O.hE _ _ _ _ hedge, hrl⟩, ?_⟩
      simp only [List.cons_append, pairmap, hpm, hcol]

/-- **Traces to words (sparse target).** A trace accepted by `G` is the trace of a word accepted by a component. -/
theorem bwdT {Bs : List VA} {O : Orc Bs} {G : Color → ST} {Gs : List ℕ} {Gf : ℕ} {tab : ST}
    (h : ckBwd O G Gs Gf tab = true) {et : List Color} {p : ℕ} (hp : p ∈ Gs) (hne : et ≠ [])
    (hr : RunG (toGA G) p et Gf) : ∃ i l, (Bs.getD i VA.empty).Acc (c0 :: l) ∧ trace (c0 :: l) = et := by
  have h0 := h
  unfold ckBwd at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨x, hx, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 h.1 p hp)
  simp only [Bool.and_eq_true] at k
  have hc : ofn x = c0 := ceq_iff.1 k.1
  obtain ⟨s, hs, hE⟩ := O.hS _ _ k.2
  obtain ⟨l, f, hf, hrl, hpm⟩ := bwdT_run h0 et p x hx hne hr
  rw [hc] at hpm
  exact ⟨ci x, l, ⟨s, hs, f, hf, vi x, hE, hrl⟩, by rw [trace_cons]; exact hpm⟩

/-! ### quotient simulation from a shared automaton, checked backward -/

/-- `tab`: state of `K` -> its image(s) in the small automaton. Only states that can reach `A` need rows. -/
def ckSim (KR VT : ST) (g : EdgePerm) (Kst A Vst Vacc : List ℕ) (tab : ST) : Bool :=
  (A.all fun a => (tab.cols a).any fun q => Vacc.any (Nat.beq q)) &&
  (tab.rows.all fun a => a.2.all fun q2 => [c0, c1, c2, c3].all fun c =>
    (KR.cols (4 * a.1 + cn c)).all fun v => (tab.cols v).any fun q =>
      (VT.cols (4 * q + cn (g c))).any (Nat.beq q2)) &&
  (Kst.all fun s => (tab.cols s).all fun q => Vst.any (Nat.beq q))

theorem simB_run {KR VT : ST} {g : EdgePerm} {Kst A Vst Vacc : List ℕ} {tab : ST}
    (h : ckSim KR VT g Kst A Vst Vacc tab = true) (hw : wf KR = true) :
    ∀ (u : List Color) (s f q2 : ℕ), Run (redgesOf KR) s u f → q2 ∈ tab.cols f →
      ∃ q ∈ tab.cols s, Run (edgesOf VT) q (u.map g) q2
  | [], s, f, q2, hr, hq => by
    have : s = f := hr
    subst this
    exact ⟨q2, hq, rfl⟩
  | c :: u, s, f, q2, hr, hq => by
    obtain ⟨m, he, hr'⟩ := hr
    obtain ⟨qm, hqm, hrun⟩ := simB_run h hw u m f q2 hr' hq
    unfold ckSim at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨-, h2⟩, -⟩ := h
    obtain ⟨cs, hrow, hqcs⟩ := ST.mem_rows_of_cols hqm
    have hc : c ∈ [c0, c1, c2, c3] := by cases c <;> simp
    have k := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h2 _ hrow) qm hqcs) c hc)
      s (redges_cols hw he)
    obtain ⟨q, hq', k2⟩ := List.any_eq_true.1 k
    obtain ⟨y, hy, hyq⟩ := List.any_eq_true.1 k2
    have : y = qm := (nbeq_iff.1 hyq).symm
    subst this
    exact ⟨q, hq', y, mem_edges hy, hrun⟩

/-- **Quotient simulation.** A word accepted by `K` with accepting set `A` is accepted, renamed, by the small one. -/
theorem simB {KR VT : ST} {g : EdgePerm} {Kst A Vst Vacc : List ℕ} {tab : ST}
    (h : ckSim KR VT g Kst A Vst Vacc tab = true) (hw : wf KR = true) {u : List Color}
    (hu : (⟨redgesOf KR, Kst, A⟩ : VA).Acc u) : (⟨edgesOf VT, Vst, Vacc⟩ : VA).Acc (u.map g) := by
  obtain ⟨s, hs, f, hf, hr⟩ := hu
  have h0 := h
  unfold ckSim at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, -⟩, h3⟩ := h
  obtain ⟨q2, hq2, hacc⟩ := List.any_eq_true.1 (List.all_eq_true.1 h1 f hf)
  obtain ⟨a, ha, haq⟩ := List.any_eq_true.1 hacc
  have : q2 = a := nbeq_iff.1 haq
  subst this
  obtain ⟨q, hq, hrun⟩ := simB_run h0 hw u s f q2 hr hq2
  obtain ⟨b, hb, hbq⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h3 s hs) q hq)
  have : q = b := nbeq_iff.1 hbq
  subst this
  exact ⟨q, hb, q2, ha, hrun⟩

/-! ### cover of a small automaton by a list of automata, with oracles -/

def ckIncl {Bs : List VA} (O : Orc Bs) (A : VA) (tab : List (ℕ × List (ℕ × ℕ))) : Bool :=
  (A.st.all fun a => tab.any fun t => Nat.beq t.1 a && t.2.all fun q => O.sto q.1 q.2) &&
  (tab.all fun t => A.E.all fun e => !(Nat.beq e.1 t.1) || tab.any fun t2 => Nat.beq t2.1 e.2.2 &&
    t2.2.all fun q' => t.2.any fun q => Nat.beq q.1 q'.1 && O.eo q.1 q.2 e.2.1 q'.2) &&
  (tab.all fun t => !(A.acc.any (Nat.beq t.1)) || t.2.any fun q => O.ao q.1 q.2)

theorem inclU_of_ck {Bs : List VA} {O : Orc Bs} {A : VA} {tab : List (ℕ × List (ℕ × ℕ))}
    (h : ckIncl O A tab = true) : InclU A Bs tab := by
  unfold ckIncl at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨t, ht, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 h1 a ha)
    simp only [Bool.and_eq_true] at k
    exact ⟨t, ht, nbeq_iff.1 k.1, fun q hq => O.hSt _ _ (List.all_eq_true.1 k.2 q hq)⟩
  · intro t ht e he het
    have k := List.all_eq_true.1 (List.all_eq_true.1 h2 t ht) e he
    rw [nbeq_iff.2 het] at k
    simp only [Bool.not_true, Bool.false_or] at k
    obtain ⟨t2, ht2, k2⟩ := List.any_eq_true.1 k
    simp only [Bool.and_eq_true] at k2
    refine ⟨t2, ht2, nbeq_iff.1 k2.1, fun q' hq' => ?_⟩
    obtain ⟨q, hq, k3⟩ := List.any_eq_true.1 (List.all_eq_true.1 k2.2 q' hq')
    simp only [Bool.and_eq_true] at k3
    exact ⟨q, hq, nbeq_iff.1 k3.1, O.hE _ _ _ _ k3.2⟩
  · intro t ht hta
    have k := List.all_eq_true.1 h3 t ht
    have : (A.acc.any (Nat.beq t.1)) = true := List.any_eq_true.2 ⟨t.1, hta, Nat.beq_refl _⟩
    rw [this] at k
    simp only [Bool.not_true, Bool.false_or] at k
    obtain ⟨q, hq, k2⟩ := List.any_eq_true.1 k
    exact ⟨q, hq, O.hA _ _ k2⟩

/-- index form of `inclU` (keeps the component index) -/
theorem inclU_run' {A : VA} {Bs : List VA} {tab : List (ℕ × List (ℕ × ℕ))} (h : InclU A Bs tab) {u : List Color}
    (hu : A.Acc u) : ∃ i, (Bs.getD i VA.empty).Acc u := by
  obtain ⟨s, hs, f, hf, hr⟩ := hu
  obtain ⟨t, ht, rfl, hS⟩ := h.1 s hs
  obtain ⟨i, hacc⟩ := inclU_run h hf u [] t ht hr (fun q hq => ⟨q.2, hS q hq, rfl⟩)
  simp only [List.nil_append] at hacc
  exact ⟨i, hacc⟩

/-! ### level assembly with the landing given directly -/

/-- one Kempe step of a class, landing in `V0` or a renamed copy of a class of smaller level -/
def StepP (V0 : VA) (cs : List Cls) (c : Cls) : Prop :=
  ∀ {l : List Color}, c.Vf.Acc (c0 :: l) → Chain c0 l → l.getLastD c0 ≠ c0 →
    ∀ {w : Chromogram}, matchg [] (trace (c0 :: l)) w →
      ∃ l', matchg [] (trace (c0 :: l')) w ∧
        ∃ B ∈ V0 :: copies (lower cs c.lev), B.Acc ((c0 :: l').map ⇑(c.h⁻¹))

theorem coclosure_levelsP (V0 Vall : VA) (cs : List Cls)
    (hs : ∀ c ∈ cs, StepP V0 cs c)
    (hcov : ∀ u, Vall.Acc u → ∃ B ∈ V0 :: copies cs, B.Acc u) :
    ∀ et, WordTr Vall et → KempeCoclosure (GoodTr V0) et := by
  have hstep : StepOK (famsOf cs) (GoodTr V0) := by
    intro F hF et hT w hw
    obtain ⟨c, hc, hF⟩ := List.mem_flatMap.1 hF
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hF
    obtain ⟨l, hacc, hch, hl, rfl⟩ := hT
    obtain ⟨l', hm', B, hB, hBacc⟩ := hs c hc hacc hch hl hw
    refine ⟨_, hm', ?_⟩
    have hinv : ((π⁻¹)⁻¹ : EdgePerm) = π := inv_inv π
    simp only [hinv]
    have htr := trace_ren_eq (h := c.h) (rfl : (c0 :: l').map ⇑(c.h⁻¹) = _)
    rcases List.mem_cons.1 hB with rfl | hB
    · left
      refine ⟨π * c.h, l'.map ⇑(c.h⁻¹), ?_, ?_⟩
      · simpa using hBacc
      · rw [htr, List.map_map]; simp only [List.map_cons, EdgePerm.apply_zero]
        congr 1; funext x; simp
    · right
      obtain ⟨c', hc', hB⟩ := List.mem_flatMap.1 hB
      obtain ⟨π', -, rfl⟩ := List.mem_map.1 hB
      obtain ⟨hc'm, hlev⟩ := List.mem_filter.1 hc'
      have hlev : c'.lev < c.lev := by simpa using hlev
      refine ⟨⟨WordTr c'.Vf, ((π * c.h) * π')⁻¹, c'.lev⟩, mem_famsOf hc'm _, hlev, ?_⟩
      have hA := acc_ren hBacc
      have hpr := proper_of_matchg hm'
      refine ⟨(l'.map ⇑(c.h⁻¹)).map ⇑(π'⁻¹), ?_, ?_, ?_, ?_⟩
      · simpa using hA
      · have heq : ⇑(π'⁻¹ * c.h⁻¹) = fun x => π'⁻¹ (c.h⁻¹ x) := funext (EdgePerm.mul_apply _ _)
        have := chain_map (π'⁻¹ * c.h⁻¹) c0 l' hpr.1
        rw [heq] at this
        simpa [List.map_map, Function.comp_def] using this
      · have heq : ⇑(π'⁻¹ * c.h⁻¹) = fun x => π'⁻¹ (c.h⁻¹ x) := funext (EdgePerm.mul_apply _ _)
        have := lastD_map (π'⁻¹ * c.h⁻¹) l' hpr.2
        rw [heq] at this
        simpa [List.map_map, Function.comp_def] using this
      · show (List.map ⇑π (trace (c0 :: l'))).map ⇑((π * c.h * π')⁻¹) = _
        rw [← trace_map, ← trace_map, List.map_map, List.map_map]
        simp only [List.map_cons, EdgePerm.apply_zero]
        congr 1
        · simp
  refine coclosure_of_cover (famsOf cs) (GoodTr V0) (WordTr Vall) (fun _ g h => goodTr_map h g) hstep ?_
  rintro et ⟨l, hacc, hc, hl, rfl⟩
  obtain ⟨B, hB, hBacc⟩ := hcov _ hacc
  rcases List.mem_cons.1 hB with rfl | hB
  · left
    exact ⟨1, l, hBacc, by simp⟩
  · right
    obtain ⟨c, hcm, hB⟩ := List.mem_flatMap.1 hB
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hB
    refine ⟨_, mem_famsOf hcm π, ?_⟩
    have hA := acc_ren hBacc
    simp only [List.map_cons, EdgePerm.apply_zero] at hA
    refine ⟨l.map ⇑(π⁻¹), hA, chain_map π⁻¹ c0 l hc |> (by simpa using ·), lastD_map _ l hl, ?_⟩
    show (trace (c0 :: l)).map ⇑(π⁻¹) = _
    rw [← trace_map]
    simp


end FourColor.Sym.Quot

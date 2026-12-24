module

public import Fam.Sym.Levels
public import Fam.Sym.Sparse

@[expose] public section

/-!
# All classes in one automaton

The classes of a family are parts of one automaton. A state of the target of a step stands for a set of (class, color renaming) pairs, and the checks
here compare the target, the words of the contracted member and the classes with that one automaton, state by state.
-/

namespace Fam.Sym

open Color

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
      rw [this]; simp only [ite_true]
      exact cols_of_rows hwl h hj
    · have := hr _ h
      simp only [Nat.ble_eq] at this
      have hb : Nat.blt k p = false := by
        cases hb : Nat.blt k p with
        | false => rfl
        | true => simp only [Nat.blt_eq] at hb; omega
      rw [hb]; simp only [Bool.false_eq_true, ite_false]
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

/-! ### quotient simulation from a shared automaton, checked backward -/

/-- `tab`: state of `K` -> its image(s) in the small automaton. Only states that can reach `A` need rows. -/
def ckSim (KR VT : ST) (g : Ren) (Kst A Vst Vacc : List ℕ) (tab : ST) : Bool :=
  (A.all fun a => (tab.cols a).any fun q => Vacc.any (Nat.beq q)) &&
  (tab.rows.all fun a => a.2.all fun q2 => [c0, c1, c2, c3].all fun c =>
    (KR.cols (4 * a.1 + cn c)).all fun v => (tab.cols v).any fun q =>
      (VT.cols (4 * q + cn (g c))).any (Nat.beq q2)) &&
  (Kst.all fun s => (tab.cols s).all fun q => Vst.any (Nat.beq q))

theorem simB_run {KR VT : ST} {g : Ren} {Kst A Vst Vacc : List ℕ} {tab : ST}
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
theorem simB {KR VT : ST} {g : Ren} {Kst A Vst Vacc : List ℕ} {tab : ST}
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
    ∀ {w : Shape}, MS (trace (c0 :: l)) w →
      ∃ l', MS (trace (c0 :: l')) w ∧
        ∃ B ∈ V0 :: copies (lower cs c.lev), B.Acc ((c0 :: l').map ⇑(c.h⁻¹))

theorem coclosure_levelsP (V0 Vall : VA) (cs : List Cls)
    (hs : ∀ c ∈ cs, StepP V0 cs c)
    (hcov : ∀ u, Vall.Acc u → ∃ B ∈ V0 :: copies cs, B.Acc u) :
    ∀ et, WordTr Vall et → Leads (GoodTr V0) et := by
  have hstep : StepOK (famsOf cs) (GoodTr V0) := by
    intro F hF et hT w hw
    obtain ⟨c, hc, hF⟩ := List.mem_flatMap.1 hF
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hF
    obtain ⟨l, hacc, hch, hl, rfl⟩ := hT
    obtain ⟨l', hm', B, hB, hBacc⟩ := hs c hc hacc hch hl hw
    refine ⟨_, hm', ?_⟩
    have hinv : ((π⁻¹)⁻¹ : Ren) = π := inv_inv π
    simp only [hinv]
    have htr := trace_ren_eq (h := c.h) (rfl : (c0 :: l').map ⇑(c.h⁻¹) = _)
    rcases List.mem_cons.1 hB with rfl | hB
    · left
      refine ⟨π * c.h, l'.map ⇑(c.h⁻¹), ?_, ?_⟩
      · simpa using hBacc
      · rw [htr, List.map_map]; simp only [List.map_cons, Ren.apply_c0]
        congr 1; funext x; simp
    · right
      obtain ⟨c', hc', hB⟩ := List.mem_flatMap.1 hB
      obtain ⟨π', -, rfl⟩ := List.mem_map.1 hB
      obtain ⟨hc'm, hlev⟩ := List.mem_filter.1 hc'
      have hlev : c'.lev < c.lev := by simpa using hlev
      refine ⟨⟨WordTr c'.Vf, ((π * c.h) * π')⁻¹, c'.lev⟩, mem_famsOf hc'm _, hlev, ?_⟩
      have hA := acc_ren hBacc
      have hpr := proper_of_fills hm'
      refine ⟨(l'.map ⇑(c.h⁻¹)).map ⇑(π'⁻¹), ?_, ?_, ?_, ?_⟩
      · simpa using hA
      · have heq : ⇑(π'⁻¹ * c.h⁻¹) = fun x => π'⁻¹ (c.h⁻¹ x) := funext (Ren.mul_apply _ _)
        have := chain_map (π'⁻¹ * c.h⁻¹) c0 l' hpr.1
        rw [heq] at this
        simpa [List.map_map, Function.comp_def] using this
      · have heq : ⇑(π'⁻¹ * c.h⁻¹) = fun x => π'⁻¹ (c.h⁻¹ x) := funext (Ren.mul_apply _ _)
        have := lastD_map (π'⁻¹ * c.h⁻¹) l' hpr.2
        rw [heq] at this
        simpa [List.map_map, Function.comp_def] using this
      · show (List.map ⇑π (trace (c0 :: l'))).map ⇑((π * c.h * π')⁻¹) = _
        rw [← trace_map, ← trace_map, List.map_map, List.map_map]
        simp only [List.map_cons]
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
    simp only [List.map_cons, Ren.apply_c0] at hA
    refine ⟨l.map ⇑(π⁻¹), hA, chain_map π⁻¹ c0 l hc |> (by simpa using ·), lastD_map _ l hl, ?_⟩
    show (trace (c0 :: l)).map ⇑(π⁻¹) = _
    rw [← trace_map]
    simp

theorem run_ren' {g : Ren} {E : Edges} : ∀ (v : List Color) (p q : ℕ),
    Run E p v q → Run (renE g E) p (v.map g) q
  | [], _, _, h => h
  | c :: v, p, q, ⟨m, hm, hr⟩ => ⟨m, List.mem_map.2 ⟨(p, c, m), hm, rfl⟩, run_ren' v m q hr⟩

theorem ren_acc {g : Ren} {V : VA} {u : List Color} (h : V.Acc u) : (V.ren g).Acc (u.map g) := by
  obtain ⟨s, hs, f, hf, hr⟩ := h
  exact ⟨s, hs, f, hf, run_ren' _ _ _ hr⟩

/-- a word accepted after one renaming is accepted, after any other renaming, by a renamed copy -/
theorem ren_acc_any {V : VA} {u : List Color} {a : Ren} (h : V.Acc (u.map a)) (b : Ren) :
    (V.ren (b * a⁻¹)).Acc (u.map b) := by
  have := ren_acc (g := b * a⁻¹) h
  rw [List.map_map] at this
  have he : (⇑(b * a⁻¹) ∘ ⇑a) = ⇑b := by funext c; simp [Ren.mul_apply]
  rwa [he] at this

theorem mem_allPerms (π : Ren) : π ∈ allPerms := by cases π <;> simp [allPerms]

/-! ### the shared automaton and its components -/

structure KA where
  KR : ST
  st : List ℕ

def KA.va (K : KA) (A : List ℕ) : VA := ⟨redgesOf K.KR, K.st, A⟩

def accOf (accT : ST) : List ℕ := accT.rows.map (·.1)

theorem mem_accOf {accT : ST} {v : ℕ} (h : ((accT.cols v).any fun _ => true) = true) : v ∈ accOf accT := by
  obtain ⟨j, hj, -⟩ := List.any_eq_true.1 h
  obtain ⟨cs, h1, -⟩ := ST.mem_rows_of_cols hj
  exact List.mem_map.2 ⟨_, h1, rfl⟩

def comps (V0 : VA) (h : Ren) (K : KA) (acc : List ℕ) : List VA :=
  V0.ren h :: allPerms.map fun π => (K.va acc).ren π

def permOf (i : ℕ) : Ren := allPerms.getD (i - 1) .same

theorem comps_zero {V0 : VA} {h : Ren} {K : KA} {acc : List ℕ} :
    (comps V0 h K acc).getD 0 VA.empty = V0.ren h := rfl

theorem comps_mid {V0 : VA} {h : Ren} {K : KA} {acc : List ℕ} {i : ℕ} (h1 : 0 < i) (h7 : i < 7) :
    (comps V0 h K acc).getD i VA.empty = (K.va acc).ren (permOf i) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  all_goals rfl

theorem comps_big {V0 : VA} {h : Ren} {K : KA} {acc : List ℕ} {i : ℕ} (h7 : 7 ≤ i) :
    (comps V0 h K acc).getD i VA.empty = VA.empty := by
  unfold List.getD
  rw [List.getElem?_eq_none (by simp [comps, allPerms]; omega)]
  rfl

def kOrc (V0 : VA) (h : Ren) (K : KA) (accT : ST) : Orc (comps V0 h K (accOf accT)) where
  eo i v c v' :=
    bif Nat.beq i 0 then edgeB V0.E v (h⁻¹ c) v'
    else Nat.blt i 7 && (K.KR.cols (4 * v' + cn ((permOf i)⁻¹ c))).any (Nat.beq v)
  ao i v :=
    bif Nat.beq i 0 then V0.acc.any (Nat.beq v) else Nat.blt i 7 && (accT.cols v).any fun _ => true
  so i v :=
    bif Nat.beq i 0 then V0.st.any fun s => edgeB V0.E s c0 v
    else Nat.blt i 7 && K.st.any fun s => (K.KR.cols (4 * v + cn c0)).any (Nat.beq s)
  sto i v :=
    bif Nat.beq i 0 then V0.st.any (Nat.beq v) else Nat.blt i 7 && K.st.any (Nat.beq v)
  hE := by
    intro i v c v' hh
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.beq_refl, Bool.cond_true] at hh
      rw [comps_zero]
      exact List.mem_map.2 ⟨(v, h⁻¹ c, v'), edgeB_iff.1 hh, by simp⟩
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq] at hh
      obtain ⟨h7, hh⟩ := hh
      rw [comps_mid (by omega) h7]
      obtain ⟨y, hy, hyv⟩ := List.any_eq_true.1 hh
      have : v = y := nbeq_iff.1 hyv
      subst this
      exact List.mem_map.2 ⟨(v, (permOf i)⁻¹ c, v'), mem_redges hy, by simp⟩
  hA := by
    intro i v hh
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.beq_refl, Bool.cond_true] at hh
      rw [comps_zero]
      obtain ⟨y, hy, hyv⟩ := List.any_eq_true.1 hh
      have : v = y := nbeq_iff.1 hyv
      subst this
      exact hy
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq] at hh
      obtain ⟨h7, hh⟩ := hh
      rw [comps_mid (by omega) h7]
      exact mem_accOf hh
  hS := by
    intro i v hh
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.beq_refl, Bool.cond_true] at hh
      rw [comps_zero]
      obtain ⟨s, hs, he⟩ := List.any_eq_true.1 hh
      exact ⟨s, hs, List.mem_map.2 ⟨(s, c0, v), edgeB_iff.1 he, by simp⟩⟩
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq] at hh
      obtain ⟨h7, hh⟩ := hh
      rw [comps_mid (by omega) h7]
      obtain ⟨s, hs, he⟩ := List.any_eq_true.1 hh
      obtain ⟨y, hy, hys⟩ := List.any_eq_true.1 he
      have : s = y := nbeq_iff.1 hys
      subst this
      exact ⟨s, hs, List.mem_map.2 ⟨(s, c0, v), mem_redges hy, by simp⟩⟩
  hSt := by
    intro i v hh
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.beq_refl, Bool.cond_true] at hh
      rw [comps_zero]
      obtain ⟨y, hy, hyv⟩ := List.any_eq_true.1 hh
      have : v = y := nbeq_iff.1 hyv
      subst this
      exact hy
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq] at hh
      obtain ⟨h7, hh⟩ := hh
      rw [comps_mid (by omega) h7]
      obtain ⟨y, hy, hyv⟩ := List.any_eq_true.1 hh
      have : v = y := nbeq_iff.1 hyv
      subst this
      exact hy

/-! ### classes over the shared automaton -/

structure KCls where
  VT : ST
  Vst : List ℕ
  Vacc : List ℕ
  /-- renaming from the shared automaton's colors to the class's -/
  g : Ren
  /-- accepting states of the shared automaton that make up the class -/
  A : List ℕ
  tab : ST
  h : Ren
  lev : ℕ

def KCls.vf (k : KCls) : VA := ⟨edgesOf k.VT, k.Vst, k.Vacc⟩

def KCls.toCls (k : KCls) : Cls := ⟨k.vf, k.h, VA.empty, k.lev⟩

def SimOK (K : KA) (k : KCls) : Prop := ckSim K.KR k.VT k.g K.st k.A k.Vst k.Vacc k.tab = true

/-- every accepting state listed in `accT` belongs to the class it names, and that class has level below `n` -/
def ckAcc (ks : List KCls) (n : ℕ) (accT : ST) : Bool :=
  accT.rows.all fun a => a.2.any fun i =>
    match ks[i]? with
    | some k => Nat.blt k.lev n && k.A.any (Nat.beq a.1)
    | none => false

theorem low_of_mem {K : KA} (hw : wf K.KR = true) {ks : List KCls} (hsim : ∀ k ∈ ks, SimOK K k) {n : ℕ} {accT : ST}
    (hacc : ckAcc ks n accT = true) :
    ∀ u, (K.va (accOf accT)).Acc u → ∃ c ∈ lower (ks.map KCls.toCls) n, ∃ a : Ren, c.Vf.Acc (u.map a) := by
  rintro u ⟨s, hs, f, hf, hr⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
  obtain ⟨i, hi, k1⟩ := List.any_eq_true.1 (List.all_eq_true.1 hacc a ha)
  cases hk : ks[i]? with
  | none => rw [hk] at k1; simp at k1
  | some k =>
    rw [hk] at k1
    simp only [Bool.and_eq_true, Nat.blt_eq] at k1
    obtain ⟨hlev, hA⟩ := k1
    obtain ⟨y, hy, hya⟩ := List.any_eq_true.1 hA
    have : a.1 = y := nbeq_iff.1 hya
    have hkm : k ∈ ks := List.mem_of_getElem? hk
    refine ⟨k.toCls, List.mem_filter.2 ⟨List.mem_map.2 ⟨k, hkm, rfl⟩, decide_eq_true hlev⟩, k.g, ?_⟩
    exact simB (hsim k hkm) hw ⟨s, hs, a.1, this ▸ hy, hr⟩

/-! ### one class step from a sparse certificate -/

/-! ### the cover -/

/-! ### everything together -/

structure Nxt (Bs : List VA) where
  nx : ℕ → ℕ → Color → List ℕ
  hN : ∀ i v c v', v' ∈ nx i v c → (v, c, v') ∈ (Bs.getD i VA.empty).E

def code (v i : ℕ) (c : Color) : ℕ := 32 * v + 4 * i + cn c

theorem cn_lt (c : Color) : cn c < 4 := by cases c <;> simp [cn]

theorem ci_code {v i : ℕ} {c : Color} (hi : i < 8) : ci (code v i c) = i := by
  have := cn_lt c
  unfold ci code
  omega

theorem vi_code {v i : ℕ} {c : Color} (hi : i < 8) : vi (code v i c) = v := by
  have := cn_lt c
  unfold vi code
  omega

theorem ofn_code {v i : ℕ} {c : Color} : ofn (code v i c) = c := by
  have h : code v i c = 4 * (8 * v + i) + cn c := by unfold code; ring
  rw [h, ofn_key]

theorem ci_lt (x : ℕ) : ci x < 8 := Nat.mod_lt _ (by decide)

theorem add_add_self (a e : Color) : a + (a + e) = e := by cases a <;> cases e <;> rfl

def ckBwd2 {Bs : List VA} (O : Orc Bs) (N : Nxt Bs) (G : Color → ST) (Gs : List ℕ) (Gf : ℕ) (tab : ST) : Bool :=
  (Gs.all fun p => (tab.cols p).any fun x => ceq (ofn x) c0 && O.so (ci x) (vi x)) &&
  ([c0, c1, c2, c3].all fun e => (G e).rows.all fun a => !(Nat.beq a.1 Gf) && a.2.all fun p' =>
    (tab.cols a.1).all fun x =>
      bif Nat.beq p' Gf then O.ao (ci x) (vi x) && ceq e (ofn x)
      else (N.nx (ci x) (vi x) (ofn x + e)).any fun v' =>
        (tab.cols p').any (Nat.beq (code v' (ci x) (ofn x + e))))

theorem bwdT2_run {Bs : List VA} {O : Orc Bs} {N : Nxt Bs} {G : Color → ST} {Gs : List ℕ} {Gf : ℕ} {tab : ST}
    (h : ckBwd2 O N G Gs Gf tab = true) :
    ∀ (et : List Color) (p x : ℕ), x ∈ tab.cols p → et ≠ [] → RunG (toGA G) p et Gf →
      ∃ l f, f ∈ (Bs.getD (ci x) VA.empty).acc ∧ Run (Bs.getD (ci x) VA.empty).E (vi x) l f ∧
        steps (ofn x) (l ++ [c0]) = et
  | [], _, _, _, hne, _ => absurd rfl hne
  | e :: et, p, x, hx, _, hr => by
    have h0 := h
    unfold ckBwd2 at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, h2⟩ := h
    have hrow : ∀ (e : Color) (a : ℕ × List ℕ), a ∈ (G e).rows →
        (!(Nat.beq a.1 Gf) && a.2.all fun p' => (tab.cols a.1).all fun x =>
          bif Nat.beq p' Gf then O.ao (ci x) (vi x) && ceq e (ofn x)
          else (N.nx (ci x) (vi x) (ofn x + e)).any fun v' =>
            (tab.cols p').any (Nat.beq (code v' (ci x) (ofn x + e)))) = true := by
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
      simp only [Bool.cond_true, Bool.and_eq_true] at k2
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
      simp [steps]
    · have hb : Nat.beq p2 Gf = false := by
        cases hb : Nat.beq p2 Gf with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hg
      rw [hb] at k2
      simp only [Bool.cond_false, List.any_eq_true] at k2
      obtain ⟨v', hv', x2, hx2, hbe⟩ := k2
      have hx2e : x2 = code v' (ci x) (ofn x + e) := (nbeq_iff.1 hbe).symm
      have hne : et ≠ [] := by
        rintro rfl
        exact hg hr'
      obtain ⟨l, f, hf, hrl, hpm⟩ := bwdT2_run h0 et p2 x2 hx2 hne hr'
      rw [hx2e, ci_code (ci_lt x)] at hf
      rw [hx2e, ci_code (ci_lt x), vi_code (ci_lt x)] at hrl
      rw [hx2e, ofn_code] at hpm
      refine ⟨(ofn x + e) :: l, f, hf, ⟨v', N.hN _ _ _ _ hv', hrl⟩, ?_⟩
      · have hpm' : steps (ofn x + e) (l ++ [c0]) = et := hpm
        simp only [List.cons_append, steps, hpm', add_add_self]

theorem bwdT2 {Bs : List VA} {O : Orc Bs} {N : Nxt Bs} {G : Color → ST} {Gs : List ℕ} {Gf : ℕ} {tab : ST}
    (h : ckBwd2 O N G Gs Gf tab = true) {et : List Color} {p : ℕ} (hp : p ∈ Gs) (hne : et ≠ [])
    (hr : RunG (toGA G) p et Gf) : ∃ i l, (Bs.getD i VA.empty).Acc (c0 :: l) ∧ trace (c0 :: l) = et := by
  have h0 := h
  unfold ckBwd2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨x, hx, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 h.1 p hp)
  simp only [Bool.and_eq_true] at k
  have hc : ofn x = c0 := ceq_iff.1 k.1
  obtain ⟨s, hs, hE⟩ := O.hS _ _ k.2
  obtain ⟨l, f, hf, hrl, hpm⟩ := bwdT2_run h0 et p x hx hne hr
  rw [hc] at hpm
  exact ⟨ci x, l, ⟨s, hs, f, hf, vi x, hE, hrl⟩, by rw [trace_cons]; exact hpm⟩

/-! ### the successor oracle for the joined components -/

/-- every forward edge of `KF` is a reverse edge of `KR` -/
def ckKF (KF KR : ST) : Bool :=
  KF.rows.all fun a => a.2.all fun v' => (KR.cols (4 * v' + a.1 % 4)).any (Nat.beq (a.1 / 4))

/-- every forward edge of `G0T` is an edge of `V0` -/
def ckG0 (G0T : ST) (V0 : VA) : Bool :=
  G0T.rows.all fun a => a.2.all fun v' => edgeB V0.E (a.1 / 4) (ofn a.1) v'

theorem kf_sound {KF KR : ST} (h : ckKF KF KR = true) {v v' : ℕ} {c : Color}
    (hm : v' ∈ KF.cols (4 * v + cn c)) : (v, c, v') ∈ redgesOf KR := by
  obtain ⟨cs, hrow, hv⟩ := ST.mem_rows_of_cols hm
  have k := List.all_eq_true.1 (List.all_eq_true.1 h _ hrow) v' hv
  obtain ⟨y, hy, hyv⟩ := List.any_eq_true.1 k
  have hk : (4 * v + cn c) % 4 = cn c := by have := cn_lt c; omega
  have hd : (4 * v + cn c) / 4 = v := key_div v c
  simp only [hk, hd] at hy hyv
  have : v = y := nbeq_iff.1 hyv
  subst this
  exact mem_redges hy

theorem g0_sound {G0T : ST} {V0 : VA} (h : ckG0 G0T V0 = true) {v v' : ℕ} {c : Color}
    (hm : v' ∈ G0T.cols (4 * v + cn c)) : (v, c, v') ∈ V0.E := by
  obtain ⟨cs, hrow, hv⟩ := ST.mem_rows_of_cols hm
  have k := List.all_eq_true.1 (List.all_eq_true.1 h _ hrow) v' hv
  rw [key_div, ofn_key] at k
  exact edgeB_iff.1 k

def kNxt (V0 : VA) (h : Ren) (K : KA) (accT : ST) (KF G0T : ST)
    (hKF : ckKF KF K.KR = true) (hG0 : ckG0 G0T V0 = true) : Nxt (comps V0 h K (accOf accT)) where
  nx i v c :=
    bif Nat.beq i 0 then G0T.cols (4 * v + cn (h⁻¹ c))
    else bif Nat.blt i 7 then KF.cols (4 * v + cn ((permOf i)⁻¹ c)) else []
  hN := by
    intro i v c v' hm
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.beq_refl, Bool.cond_true] at hm
      rw [comps_zero]
      exact List.mem_map.2 ⟨(v, h⁻¹ c, v'), g0_sound hG0 hm, by simp⟩
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, Bool.cond_false] at hm
      by_cases h7 : i < 7
      · have : Nat.blt i 7 = true := (Nat.blt_eq ▸ h7 : _)
        rw [this] at hm
        simp only [Bool.cond_true] at hm
        rw [comps_mid (by omega) h7]
        exact List.mem_map.2 ⟨(v, (permOf i)⁻¹ c, v'), kf_sound hKF hm, by simp⟩
      · have : Nat.blt i 7 = false := by
          cases hh : Nat.blt i 7 with
          | false => rfl
          | true => exact absurd (by simpa using hh) h7
        rw [this] at hm
        simp at hm

/-! ### table versions of the color renamings (no group-instance unfolding in the kernel) -/

def einv : Ren → Color → Color
  | .same, c => c
  | .swap23, c => Ren.swap23 c
  | .swap12, c => Ren.swap12 c
  | .rot, c => Ren.tor c
  | .tor, c => Ren.rot c
  | .swap13, c => Ren.swap13 c

theorem einv_eq : ∀ (g : Ren) (c : Color), einv g c = g⁻¹ c := by decide

def pinvT (i : ℕ) (c : Color) : Color :=
  bif Nat.beq i 1 then c else bif Nat.beq i 2 then einv .swap23 c else bif Nat.beq i 3 then einv .swap12 c
  else bif Nat.beq i 4 then einv .rot c else bif Nat.beq i 5 then einv .tor c else einv .swap13 c

theorem pinvT_eq {i : ℕ} (h1 : 0 < i) (h7 : i < 7) (c : Color) : pinvT i c = (permOf i)⁻¹ c := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  all_goals (rw [← einv_eq]; cases c <;> rfl)

def kOrc2 (V0 : VA) (h : Ren) (K : KA) (accT : ST) : Orc (comps V0 h K (accOf accT)) where
  eo i v c v' :=
    bif Nat.beq i 0 then edgeB V0.E v (einv h c) v'
    else Nat.blt i 7 && (K.KR.cols (4 * v' + cn (pinvT i c))).any (Nat.beq v)
  ao := (kOrc V0 h K accT).ao
  so := (kOrc V0 h K accT).so
  sto := (kOrc V0 h K accT).sto
  hE := by
    intro i v c v' hh
    apply (kOrc V0 h K accT).hE
    by_cases hi : i = 0
    · subst hi
      simp only [kOrc, Nat.beq_refl, Bool.cond_true] at hh ⊢
      rwa [einv_eq] at hh
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [kOrc, hb, Bool.cond_false, Bool.and_eq_true, Nat.blt_eq] at hh ⊢
      obtain ⟨h7, hh⟩ := hh
      rw [pinvT_eq (by omega) h7] at hh
      exact ⟨h7, hh⟩
  hA := (kOrc V0 h K accT).hA
  hS := (kOrc V0 h K accT).hS
  hSt := (kOrc V0 h K accT).hSt

def kNxt2 (V0 : VA) (h : Ren) (K : KA) (accT : ST) (KF G0T : ST)
    (hKF : ckKF KF K.KR = true) (hG0 : ckG0 G0T V0 = true) : Nxt (comps V0 h K (accOf accT)) where
  nx i v c :=
    bif Nat.beq i 0 then G0T.cols (4 * v + cn (einv h c))
    else bif Nat.blt i 7 then KF.cols (4 * v + cn (pinvT i c)) else []
  hN := by
    intro i v c v' hm
    apply (kNxt V0 h K accT KF G0T hKF hG0).hN
    by_cases hi : i = 0
    · subst hi
      simp only [kNxt, Nat.beq_refl, Bool.cond_true] at hm ⊢
      rwa [einv_eq] at hm
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [kNxt, hb, Bool.cond_false] at hm ⊢
      by_cases h7 : i < 7
      · have : Nat.blt i 7 = true := by simpa using h7
        rw [this] at hm ⊢
        simp only [Bool.cond_true] at hm ⊢
        rwa [pinvT_eq (by omega) h7] at hm
      · have : Nat.blt i 7 = false := by
          cases hh : Nat.blt i 7 with
          | false => rfl
          | true => exact absurd (by simpa using hh) h7
        rw [this] at hm
        simp at hm

/-- `stepP_of2` for any oracles over the joined components. -/
theorem stepP_gen {V0 : VA} {K : KA} {cs : List Cls} {c : Cls} {accT : ST}
    (O : Orc (comps V0 c.h K (accOf accT))) (N : Nxt (comps V0 c.h K (accOf accT)))
    {W : Edges} {G : Color → ST} {Ws Gs : List ℕ} {Wf Gf : ℕ} {T : CT} {S : AStore}
    {tabF : List (ℕ × Color × ℕ)} {tabB : ST}
    (hfwd : FwdOK c.Vf W Ws Wf tabF)
    (hchk : Check W G Ws Wf Gs Gf T S)
    (hbwd : ckBwd2 O N G Gs Gf tabB = true)
    (hgf : Gf ∉ Gs)
    (hlow : ∀ u, (K.va (accOf accT)).Acc u → ∃ c' ∈ lower cs c.lev, ∃ a : Ren, c'.Vf.Acc (u.map a)) :
    StepP V0 cs c := by
  intro l hacc hc hl w hm
  obtain ⟨p, hp, hr⟩ := fwd hfwd hacc hc hl
  obtain ⟨et', hm', i, hi, hr'⟩ := cert_sound hchk hp hr hm
  have hne : et' ≠ [] := by
    rintro rfl
    have : i = Gf := hr'
    exact hgf (this ▸ hi)
  obtain ⟨j, l', hacc', htr⟩ := bwdT2 hbwd hi hne hr'
  refine ⟨l', htr ▸ hm', ?_⟩
  by_cases hj : j = 0
  · subst hj
    rw [comps_zero] at hacc'
    exact ⟨V0, List.mem_cons_self, acc_ren hacc'⟩
  · by_cases h7 : j < 7
    · rw [comps_mid (by omega) h7] at hacc'
      obtain ⟨c', hc', a, ha⟩ := hlow _ (acc_ren hacc')
      rw [List.map_map] at ha
      have he : (⇑a ∘ ⇑(permOf j)⁻¹) = ⇑(a * (permOf j)⁻¹) := by funext x; simp [Ren.mul_apply]
      rw [he] at ha
      refine ⟨c'.Vf.ren (c.h⁻¹ * (a * (permOf j)⁻¹)⁻¹), List.mem_cons_of_mem _ ?_, ren_acc_any ha _⟩
      exact List.mem_flatMap.2 ⟨c', hc', List.mem_map.2 ⟨_, mem_allPerms _, rfl⟩⟩
    · rw [comps_big (by omega)] at hacc'
      obtain ⟨s, hs, -⟩ := hacc'
      simp [VA.empty] at hs

def ckFsim (Mk K : KA) (MaccT KF accL Q : ST) : Bool :=
  (Mk.st.all fun s => K.st.any fun k => (Q.cols s).any (Nat.beq k)) &&
  (Mk.KR.rows.all fun a => a.2.all fun v => (Q.cols v).all fun q =>
    (KF.cols (4 * q + a.1 % 4)).any fun q' => (Q.cols (a.1 / 4)).any (Nat.beq q')) &&
  (MaccT.rows.all fun a => (Q.cols a.1).all fun q => (accL.cols q).any fun _ => true)

theorem fsim_run {Mk K : KA} {MaccT KF accL Q : ST} (h : ckFsim Mk K MaccT KF accL Q = true)
    (hw : wf Mk.KR = true) (hKF : ckKF KF K.KR = true) :
    ∀ (u : List Color) (v f k q : ℕ), Run (redgesOf Mk.KR) v u f → q ∈ Q.cols v →
      Run (redgesOf K.KR) k [] q → ∃ q2 ∈ Q.cols f, Run (redgesOf K.KR) q u q2
  | [], v, f, k, q, hr, hq, _ => by
    have : v = f := hr
    subst this
    exact ⟨q, hq, rfl⟩
  | c :: u, v, f, k, q, hr, hq, hk => by
    obtain ⟨m, he, hr'⟩ := hr
    have hc := redges_cols hw he
    have h0 := h
    unfold ckFsim at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨-, h2⟩, -⟩ := h
    obtain ⟨cs, hrow, hvcs⟩ := ST.mem_rows_of_cols hc
    have k1 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h2 _ hrow) v hvcs) q hq
    obtain ⟨q', hq', k2⟩ := List.any_eq_true.1 k1
    obtain ⟨y, hy, hyq⟩ := List.any_eq_true.1 k2
    have hy' : q' = y := nbeq_iff.1 hyq
    subst hy'
    have hmod : (4 * m + cn c) % 4 = cn c := by have := cn_lt c; omega
    have hdiv : (4 * m + cn c) / 4 = m := key_div m c
    rw [hmod] at hq'
    rw [hdiv] at hy
    have he2 := kf_sound hKF hq'
    obtain ⟨q2, hq2, hrun⟩ := fsim_run h0 hw hKF u m f q' q' hr' hy rfl
    exact ⟨q2, hq2, q', he2, hrun⟩

/-- **Small target into the shared automaton.** -/
theorem fsim {Mk K : KA} {MaccT KF accL Q : ST} (h : ckFsim Mk K MaccT KF accL Q = true)
    (hw : wf Mk.KR = true) (hKF : ckKF KF K.KR = true) {u : List Color}
    (hu : (Mk.va (accOf MaccT)).Acc u) : (K.va (accOf accL)).Acc u := by
  obtain ⟨s, hs, f, hf, hr⟩ := hu
  have h0 := h
  unfold ckFsim at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, -⟩, h3⟩ := h
  obtain ⟨k, hk, k1⟩ := List.any_eq_true.1 (List.all_eq_true.1 h1 s hs)
  obtain ⟨q, hq, hqk⟩ := List.any_eq_true.1 k1
  have : k = q := nbeq_iff.1 hqk
  subst this
  obtain ⟨q2, hq2, hrun⟩ := fsim_run h0 hw hKF u s f k k hr hq rfl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
  have k3 := List.all_eq_true.1 (List.all_eq_true.1 h3 a ha) q2 hq2
  exact ⟨k, hk, q2, mem_accOf k3, hrun⟩

structure IEnt where
  a : ℕ
  S : List (ℕ × ℕ)
  nx : List (Color × ℕ × ℕ)

inductive ETree
  | nil
  | leaf (i : ℕ) (t : IEnt)
  | node (p : ℕ) (l r : ETree)

def ETree.rows : ETree → List IEnt
  | .nil => []
  | .leaf _ t => [t]
  | .node _ l r => l.rows ++ r.rows

def ETree.get : ETree → ℕ → Option IEnt
  | .nil, _ => none
  | .leaf i t, k => if Nat.beq i k then some t else none
  | .node p l r, k => if Nat.blt k p then l.get k else r.get k

theorem ETree.mem_of_get : ∀ {T : ETree} {k : ℕ} {t : IEnt}, T.get k = some t → t ∈ T.rows
  | .nil, _, _, h => by simp [ETree.get] at h
  | .leaf i t', k, t, h => by
    unfold ETree.get at h
    split at h
    · cases h; simp [ETree.rows]
    · cases h
  | .node p l r, k, t, h => by
    unfold ETree.get at h
    simp only [ETree.rows, List.mem_append]
    split at h
    · exact Or.inl (ETree.mem_of_get h)
    · exact Or.inr (ETree.mem_of_get h)

def entOK {Bs : List VA} (O : Orc Bs) (t t2 : IEnt) (c : Color) : Bool :=
  t2.S.all fun q' => t.S.any fun q => Nat.beq q.1 q'.1 && O.eo q.1 q.2 c q'.2

theorem cover_of' {V0 Vall : VA} {K : KA} {cs : List Cls} {accT : ST} {tab : List (ℕ × List (ℕ × ℕ))}
    (hincl : InclU Vall (comps V0 1 K (accOf accT)) tab)
    (hlow : ∀ u, (K.va (accOf accT)).Acc u → ∃ c' ∈ cs, ∃ a : Ren, c'.Vf.Acc (u.map a)) :
    ∀ u, Vall.Acc u → ∃ B ∈ V0 :: copies cs, B.Acc u := by
  intro u hu
  obtain ⟨i, hacc⟩ := inclU_run' hincl hu
  have hid : u.map ⇑(1 : Ren) = u := by simp
  by_cases hj : i = 0
  · subst hj
    rw [comps_zero] at hacc
    have := acc_ren hacc
    simp only [inv_one] at this
    exact ⟨V0, List.mem_cons_self, hid ▸ this⟩
  · by_cases h7 : i < 7
    · rw [comps_mid (by omega) h7] at hacc
      obtain ⟨c', hc', a, ha⟩ := hlow _ (acc_ren hacc)
      rw [List.map_map] at ha
      have he : (⇑a ∘ ⇑(permOf i)⁻¹) = ⇑(a * (permOf i)⁻¹) := by funext x; simp [Ren.mul_apply]
      rw [he] at ha
      have := ren_acc_any ha 1
      rw [hid] at this
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c', hc', List.mem_map.2 ⟨_, mem_allPerms _, rfl⟩⟩), this⟩
    · rw [comps_big (by omega)] at hacc
      obtain ⟨s, hs, -⟩ := hacc
      simp [VA.empty] at hs

def stF {Bs : List VA} (O : Orc Bs) (A : VA) (T : ETree) (stH : List ℕ) : Bool :=
  A.st.all fun a => stH.any fun j => match T.get j with
    | some t => Nat.beq t.a a && t.S.all fun q => O.sto q.1 q.2
    | none => false

def rowF {Bs : List VA} (O : Orc Bs) (A : VA) (T : ETree) (t : IEnt) : Bool :=
  (A.E.all fun e => !(Nat.beq e.1 t.a) || t.nx.any fun h =>
    ceq h.1 e.2.1 && Nat.beq h.2.1 e.2.2 && match T.get h.2.2 with
      | some t2 => Nat.beq t2.a e.2.2 && entOK O t t2 e.2.1
      | none => false) &&
  (!(A.acc.any (Nat.beq t.a)) || t.S.any fun q => O.ao q.1 q.2)

/-- a test of every entry, by walking the tree -/
def ETree.all (f : IEnt → Bool) : ETree → Bool
  | .nil => true
  | .leaf _ t => f t
  | .node _ l r => l.all f && r.all f

theorem ETree.all_rows {f : IEnt → Bool} : ∀ {T : ETree}, T.all f = true → ∀ t ∈ T.rows, f t = true
  | .nil, _, t, ht => by simp [ETree.rows] at ht
  | .leaf i u, h, t, ht => by
    simp only [ETree.rows, List.mem_singleton] at ht
    subst ht; exact h
  | .node p l r, h, t, ht => by
    simp only [ETree.all, Bool.and_eq_true] at h
    simp only [ETree.rows, List.mem_append] at ht
    exact ht.elim (ETree.all_rows h.1 t) (ETree.all_rows h.2 t)

/-- the table `G` has all edges `E`, by source and color -/
def hasE (G : ST) (E : Edges) : Bool := E.all fun e => (G.cols (4 * e.1 + cn e.2.1)).any (Nat.beq e.2.2)

/-- `rowF`, with the edges of `A` read from their table `G` -/
def rowG {Bs : List VA} (O : Orc Bs) (acc : List ℕ) (G : ST) (T : ETree) (t : IEnt) : Bool :=
  ([c0, c1, c2, c3].all fun c => (G.cols (4 * t.a + cn c)).all fun b => t.nx.any fun h =>
    ceq h.1 c && (Nat.beq h.2.1 b && match T.get h.2.2 with
      | some t2 => Nat.beq t2.a b && entOK O t t2 c
      | none => false)) &&
  (!(acc.any (Nat.beq t.a)) || t.S.any fun q => O.ao q.1 q.2)

theorem rows_of_rowG {Bs : List VA} {O : Orc Bs} {A : VA} {G : ST} {T : ETree} (hE : hasE G A.E = true)
    (h : T.all (rowG O A.acc G T) = true) : T.rows.all (rowF O A T) = true := by
  refine List.all_eq_true.2 fun t ht => ?_
  have h1 := ETree.all_rows h t ht
  simp only [rowG, Bool.and_eq_true] at h1
  unfold rowF
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.2 fun e he => ?_, h1.2⟩
  cases hb : Nat.beq e.1 t.a with
  | false => rfl
  | true =>
    have ha : e.1 = t.a := nbeq_iff.1 hb
    obtain ⟨b, hb1, hb2⟩ := List.any_eq_true.1 (List.all_eq_true.1 hE e he)
    obtain rfl : e.2.2 = b := nbeq_iff.1 hb2
    rw [ha] at hb1
    have := List.all_eq_true.1 (List.all_eq_true.1 h1.1 e.2.1 (by cases e.2.1 <;> simp)) _ hb1
    simpa only [Bool.not_true, Bool.false_or, Bool.and_assoc] using this

theorem inclU_of_chunks {Bs : List VA} {O : Orc Bs} {A : VA} {T : ETree} {stH : List ℕ}
    (h1 : stF O A T stH = true) (hr : T.rows.all (rowF O A T) = true) :
    InclU A Bs (T.rows.map fun t => (t.a, t.S)) := by
  unfold stF at h1
  have h2 : (T.rows.all fun t => A.E.all fun e => !(Nat.beq e.1 t.a) || t.nx.any fun h =>
      ceq h.1 e.2.1 && Nat.beq h.2.1 e.2.2 && match T.get h.2.2 with
        | some t2 => Nat.beq t2.a e.2.2 && entOK O t t2 e.2.1
        | none => false) = true :=
    List.all_eq_true.2 fun t ht => by
      have := List.all_eq_true.1 hr t ht; unfold rowF at this; simp only [Bool.and_eq_true] at this; exact this.1
  have h3 : (T.rows.all fun t => !(A.acc.any (Nat.beq t.a)) || t.S.any fun q => O.ao q.1 q.2) = true :=
    List.all_eq_true.2 fun t ht => by
      have := List.all_eq_true.1 hr t ht; unfold rowF at this; simp only [Bool.and_eq_true] at this; exact this.2
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, -, k⟩ := List.any_eq_true.1 (List.all_eq_true.1 h1 a ha)
    cases hg : T.get j with
    | none => rw [hg] at k; simp at k
    | some t =>
      rw [hg] at k
      simp only [Bool.and_eq_true] at k
      refine ⟨(t.a, t.S), List.mem_map.2 ⟨t, ETree.mem_of_get hg, rfl⟩, nbeq_iff.1 k.1, ?_⟩
      intro q hq
      exact O.hSt _ _ (List.all_eq_true.1 k.2 q hq)
  · intro t ht e he het
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    have k := List.all_eq_true.1 (List.all_eq_true.1 h2 t' ht') e he
    rw [nbeq_iff.2 het] at k
    simp only [Bool.not_true, Bool.false_or] at k
    obtain ⟨hh, -, k2⟩ := List.any_eq_true.1 k
    simp only [Bool.and_eq_true] at k2
    obtain ⟨⟨hc, hb⟩, k3⟩ := k2
    cases hg : T.get hh.2.2 with
    | none => rw [hg] at k3; simp at k3
    | some t2 =>
      rw [hg] at k3
      simp only [Bool.and_eq_true] at k3
      refine ⟨(t2.a, t2.S), List.mem_map.2 ⟨t2, ETree.mem_of_get hg, rfl⟩, nbeq_iff.1 k3.1, ?_⟩
      intro q' hq'
      obtain ⟨q, hq, k4⟩ := List.any_eq_true.1 (List.all_eq_true.1 k3.2 q' hq')
      simp only [Bool.and_eq_true] at k4
      exact ⟨q, hq, nbeq_iff.1 k4.1, O.hE _ _ _ _ k4.2⟩
  · intro t ht hta
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
    have k := List.all_eq_true.1 h3 t' ht'
    have : (A.acc.any (Nat.beq t'.a)) = true := List.any_eq_true.2 ⟨t'.a, hta, Nat.beq_refl _⟩
    rw [this] at k
    simp only [Bool.not_true, Bool.false_or] at k
    obtain ⟨q, hq, k2⟩ := List.any_eq_true.1 k
    exact ⟨q, hq, O.hA _ _ k2⟩

/-- oracle with component-0 edges looked up in a forward tree `G0T` (checked once by `ckG0`) instead of a scan of
`V0.E`; other components as `kOrc2`. -/
def kOrc3 (V0 : VA) (h : Ren) (K : KA) (accT : ST) (G0T : ST) (hG0 : ckG0 G0T V0 = true) :
    Orc (comps V0 h K (accOf accT)) where
  eo i v c v' :=
    bif Nat.beq i 0 then (G0T.cols (4 * v + cn (einv h c))).any (Nat.beq v')
    else (kOrc2 V0 h K accT).eo i v c v'
  ao := (kOrc V0 h K accT).ao
  so i v :=
    bif Nat.beq i 0 then V0.st.any fun s => (G0T.cols (4 * s + cn c0)).any (Nat.beq v)
    else (kOrc V0 h K accT).so i v
  sto := (kOrc V0 h K accT).sto
  hE := by
    intro i v c v' hh
    apply (kOrc2 V0 h K accT).hE
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.beq_refl, Bool.cond_true] at hh
      obtain ⟨y, hy, hyv⟩ := List.any_eq_true.1 hh
      have : v' = y := nbeq_iff.1 hyv
      subst this
      have he := g0_sound hG0 hy
      simp only [kOrc2, Nat.beq_refl, Bool.cond_true]
      exact edgeB_iff.2 he
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, Bool.cond_false] at hh
      exact hh
  hA := (kOrc V0 h K accT).hA
  hS := by
    intro i v hh
    apply (kOrc V0 h K accT).hS
    cases hb : Nat.beq i 0
    · rwa [hb] at hh
    · rw [hb] at hh
      obtain ⟨s, hs, h1⟩ := List.any_eq_true.1 hh
      obtain ⟨y, hy, hyv⟩ := List.any_eq_true.1 h1
      obtain rfl : v = y := nbeq_iff.1 hyv
      simp only [kOrc, hb, Bool.cond_true]
      exact List.any_eq_true.2 ⟨s, hs, edgeB_iff.2 (g0_sound hG0 hy)⟩
  hSt := (kOrc V0 h K accT).hSt

theorem coclosure_of_chunks {V0 Vall : VA} {K : KA} (hw : wf K.KR = true) {ks : List KCls}
    (hsim : ∀ k ∈ ks, SimOK K k)
    (hstep : ∀ k ∈ ks, StepP V0 (ks.map KCls.toCls) k.toCls)
    {n : ℕ} {accAll : ST} (hacc : ckAcc ks n accAll = true)
    {T : ETree} {stH : List ℕ} (O : Orc (comps V0 1 K (accOf accAll))) (hs : stF O Vall T stH = true)
    (hr : T.rows.all (rowF O Vall T) = true) :
    ∀ et, WordTr Vall et → Leads (GoodTr V0) et := by
  refine coclosure_levelsP V0 Vall (ks.map KCls.toCls) ?_ (cover_of' (inclU_of_chunks hs hr) ?_)
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    exact hstep k hk
  · intro u hu
    obtain ⟨c', hc', a, ha⟩ := low_of_mem hw hsim hacc u hu
    exact ⟨c', (List.mem_filter.1 hc').1, a, ha⟩

theorem edges_cols {T : ST} (hw : wf T = true) {v v' : ℕ} {c : Color} (h : (v, c, v') ∈ edgesOf T) :
    v' ∈ T.cols (4 * v + cn c) := by
  obtain ⟨a, ha, h2⟩ := List.mem_flatMap.1 h
  obtain ⟨x, hx, he⟩ := List.mem_map.1 h2
  simp only [Prod.mk.injEq] at he
  obtain ⟨h3, h4, rfl⟩ := he
  obtain ⟨k, cs⟩ := a
  simp only at h3 h4 hx
  rw [← key_eq h4 h3]
  exact cols_of_rows hw ha hx

def ckFwd (VT : ST) (st acc : List ℕ) (WT : ST) (Ws : List ℕ) (Wf : ℕ) (T : ST) : Bool :=
  wf VT &&
  (st.all fun s => (VT.cols (4 * s + 0)).all fun v' => (T.cols (4 * v' + 0)).any fun p => Ws.any (Nat.beq p)) &&
  (T.rows.all fun a => [c0, c1, c2, c3].all fun d => ceq d (ofn a.1) ||
    (VT.cols (4 * (a.1 / 4) + cn d)).all fun v' => a.2.all fun p =>
      (WT.cols (4 * p + cn (ofn a.1 + d))).any fun p' => (T.cols (4 * v' + cn d)).any (Nat.beq p')) &&
  (T.rows.all fun a => ceq (ofn a.1) c0 || !(acc.any (Nat.beq (a.1 / 4))) ||
    a.2.all fun p => (WT.cols (4 * p + cn (ofn a.1))).any (Nat.beq Wf))

theorem any_beq {p : ℕ} {l : List ℕ} (h : l.any (Nat.beq p) = true) : p ∈ l := by
  obtain ⟨x, hx, he⟩ := List.any_eq_true.1 h
  exact nbeq_iff.1 he ▸ hx

theorem fwdOK_of_ck {VT WT T : ST} {st acc Ws : List ℕ} {Wf : ℕ}
    (h : ckFwd VT st acc WT Ws Wf T = true) :
    FwdOK ⟨edgesOf VT, st, acc⟩ (edgesOf WT) Ws Wf (edgesOf T) := by
  simp only [ckFwd, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hw, h1⟩, h2⟩, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rintro s hs ⟨v, c, v'⟩ he rfl rfl
    have hc := edges_cols hw he
    have := List.all_eq_true.1 (List.all_eq_true.1 h1 _ hs) v' hc
    obtain ⟨p, hp, hq⟩ := List.any_eq_true.1 this
    exact ⟨p, any_beq hq, mem_edges (c := c0) hp⟩
  · rintro ⟨v, c, p⟩ ht ⟨v1, d, v'⟩ he rfl hd
    simp only at hd ⊢
    obtain ⟨a, ha, h4⟩ := List.mem_flatMap.1 ht
    obtain ⟨x, hx, he'⟩ := List.mem_map.1 h4
    simp only [Prod.mk.injEq] at he'
    obtain ⟨e1, e2, rfl⟩ := he'
    have hc := edges_cols hw he
    have h5 := List.all_eq_true.1 (List.all_eq_true.1 h2 _ ha) d (by cases d <;> simp)
    rw [e1, e2, Bool.or_eq_true] at h5
    rcases h5 with h5 | h5
    · exact absurd (ceq_iff.1 h5) hd
    · obtain ⟨p', hp', hq⟩ := List.any_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h5 v' hc) x hx)
      exact ⟨(v', d, p'), mem_edges (any_beq hq), rfl, rfl, (mem_edges hp')⟩
  · rintro ⟨v, c, p⟩ ht hv hne
    simp only at hv hne ⊢
    obtain ⟨a, ha, h4⟩ := List.mem_flatMap.1 ht
    obtain ⟨x, hx, he'⟩ := List.mem_map.1 h4
    simp only [Prod.mk.injEq] at he'
    obtain ⟨e1, e2, rfl⟩ := he'
    have h5 := List.all_eq_true.1 h3 _ ha
    rw [e1, e2] at h5
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h5
    rcases h5 with (h5 | h5) | h5
    · exact absurd (ceq_iff.1 h5) hne
    · have : acc.any (Nat.beq v) = true := List.any_eq_true.2 ⟨v, hv, Nat.beq_refl v⟩
      rw [this] at h5; exact absurd h5 (by simp)
    · exact (mem_edges (any_beq (List.all_eq_true.1 h5 x hx)))

end Fam.Sym

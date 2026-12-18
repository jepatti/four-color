import FourColorGeometry.Sym.JoinFast
/-! `ckIncl2` split into a start check and per-row checks, so a big cover table can be checked in chunks
(named subtrees of the entry tree, joined with `rows_node`). -/
set_option linter.all false
namespace FourColor.Sym.Quot
open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse
open FourColor.Sym.Hint (ceq)

def stF {Bs : List VA} (O : Orc Bs) (A : VA) (T : ETree) (stH : List ℕ) : Bool :=
  A.st.all fun a => stH.any fun j => match T.get j with
    | some t => Nat.beq t.a a && t.S.all fun q => O.sto q.1 q.2
    | none => false

def rowF {Bs : List VA} (O : Orc Bs) (A : VA) (T : ETree) (t : IEnt) : Bool :=
  (A.E.all fun e => !(Nat.beq e.1 t.a) || t.nx.any fun h =>
    ceq h.1 e.2.1 && Nat.beq h.2.1 e.2.2 && match T.get h.2.2 with
      | some t2 => Nat.beq t2.a e.2.2 && entOK O T t t2 e.2.1
      | none => false) &&
  (!(A.acc.any (Nat.beq t.a)) || t.S.any fun q => O.ao q.1 q.2)

theorem inclU_of_chunks {Bs : List VA} {O : Orc Bs} {A : VA} {T : ETree} {stH : List ℕ}
    (h1 : stF O A T stH = true) (hr : T.rows.all (rowF O A T) = true) :
    InclU A Bs (T.rows.map fun t => (t.a, t.S)) := by
  unfold stF at h1
  have h2 : (T.rows.all fun t => A.E.all fun e => !(Nat.beq e.1 t.a) || t.nx.any fun h =>
      ceq h.1 e.2.1 && Nat.beq h.2.1 e.2.2 && match T.get h.2.2 with
        | some t2 => Nat.beq t2.a e.2.2 && entOK O T t t2 e.2.1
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
def kOrc3 (V0 : VA) (h : EdgePerm) (K : KA) (accT : ST) (G0T : ST) (hG0 : ckG0 G0T V0 = true) :
    Orc (comps V0 h K (accOf accT)) where
  eo i v c v' :=
    bif Nat.beq i 0 then (G0T.cols (4 * v + cn (einv h c))).any (Nat.beq v')
    else (kOrc2 V0 h K accT).eo i v c v'
  ao := (kOrc V0 h K accT).ao
  so := (kOrc V0 h K accT).so
  sto := (kOrc V0 h K accT).sto
  hE := by
    intro i v c v' hh
    apply (kOrc2 V0 h K accT).hE
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.beq_refl, cond_true] at hh
      obtain ⟨y, hy, hyv⟩ := List.any_eq_true.1 hh
      have : v' = y := nbeq_iff.1 hyv
      subst this
      have he := g0_sound hG0 hy
      simp only [kOrc2, Nat.beq_refl, cond_true]
      exact edgeB_iff.2 he
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, cond_false] at hh
      exact hh
  hA := (kOrc V0 h K accT).hA
  hS := (kOrc V0 h K accT).hS
  hSt := (kOrc V0 h K accT).hSt

theorem coclosure_of_chunks {V0 Vall : VA} {K : KA} (hw : wf K.KR = true) {ks : List KCls}
    (hsim : ∀ k ∈ ks, SimOK K k)
    (hstep : ∀ k ∈ ks, StepP V0 (ks.map KCls.toCls) k.toCls)
    {n : ℕ} {accAll : ST} (hacc : ckAcc ks n accAll = true)
    {T : ETree} {stH : List ℕ} (O : Orc (comps V0 1 K (accOf accAll))) (hs : stF O Vall T stH = true)
    (hr : T.rows.all (rowF O Vall T) = true) :
    ∀ et, WordTr Vall et → KempeCoclosure (GoodTr V0) et := by
  refine coclosure_levelsP V0 Vall (ks.map KCls.toCls) ?_ (cover_of' (inclU_of_chunks hs hr) ?_)
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    exact hstep k hk
  · intro u hu
    obtain ⟨c', hc', a, ha⟩ := low_of_mem hw hsim hacc u hu
    exact ⟨c', (List.mem_filter.1 hc').1, a, ha⟩

theorem rows_node {f : IEnt → Bool} {p : ℕ} {l r : ETree} (hl : l.rows.all f = true) (hr : r.rows.all f = true) :
    (ETree.node p l r).rows.all f = true := by
  simp [ETree.rows, List.all_append, hl, hr]


end FourColor.Sym.Quot

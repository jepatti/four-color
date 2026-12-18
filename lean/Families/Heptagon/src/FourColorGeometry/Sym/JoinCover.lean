import FourColorGeometry.Sym.Join

/-!
# Indexed cover tables (many macro-states)

`InclU` with its table stored in a search tree of numbered entries. Each entry carries a state of the covered
automaton `A`, a short list of (component, state) pairs, and successor hints `(color, A-target, entry index)`.
Checking is linear in the number of entries (tree lookups), not quadratic.
-/

set_option linter.all false

namespace FourColor.Sym.Quot

open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse
open FourColor.Sym.Hint (ceq)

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

def entOK {Bs : List VA} (O : Orc Bs) (T : ETree) (t t2 : IEnt) (c : Color) : Bool :=
  t2.S.all fun q' => t.S.any fun q => Nat.beq q.1 q'.1 && O.eo q.1 q.2 c q'.2

def ckIncl2 {Bs : List VA} (O : Orc Bs) (A : VA) (T : ETree) (stH : List ℕ) : Bool :=
  (A.st.all fun a => stH.any fun j => match T.get j with
    | some t => Nat.beq t.a a && t.S.all fun q => O.sto q.1 q.2
    | none => false) &&
  (T.rows.all fun t => A.E.all fun e => !(Nat.beq e.1 t.a) || t.nx.any fun h =>
    ceq h.1 e.2.1 && Nat.beq h.2.1 e.2.2 && match T.get h.2.2 with
      | some t2 => Nat.beq t2.a e.2.2 && entOK O T t t2 e.2.1
      | none => false) &&
  (T.rows.all fun t => !(A.acc.any (Nat.beq t.a)) || t.S.any fun q => O.ao q.1 q.2)

theorem inclU_of_ck2 {Bs : List VA} {O : Orc Bs} {A : VA} {T : ETree} {stH : List ℕ}
    (h : ckIncl2 O A T stH = true) : InclU A Bs (T.rows.map fun t => (t.a, t.S)) := by
  unfold ckIncl2 at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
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

theorem cover_of' {V0 Vall : VA} {K : KA} {cs : List Cls} {accT : ST} {tab : List (ℕ × List (ℕ × ℕ))}
    (hincl : InclU Vall (comps V0 1 K (accOf accT)) tab)
    (hlow : ∀ u, (K.va (accOf accT)).Acc u → ∃ c' ∈ cs, ∃ a : EdgePerm, c'.Vf.Acc (u.map a)) :
    ∀ u, Vall.Acc u → ∃ B ∈ V0 :: copies cs, B.Acc u := by
  intro u hu
  obtain ⟨i, hacc⟩ := inclU_run' hincl hu
  have hid : u.map ⇑(1 : EdgePerm) = u := by
    conv_rhs => rw [← List.map_id u]
    congr 1
    funext x; cases x <;> rfl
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
      have he : (⇑a ∘ ⇑(permOf i)⁻¹) = ⇑(a * (permOf i)⁻¹) := by funext x; simp [EdgePerm.mul_apply]
      rw [he] at ha
      have := ren_acc_any ha 1
      rw [hid] at this
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c', hc', List.mem_map.2 ⟨_, mem_allPerms _, rfl⟩⟩), this⟩
    · rw [comps_big (by omega)] at hacc
      obtain ⟨s, hs, -⟩ := hacc
      simp [VA.empty] at hs

/-- **The joined theorem, indexed cover.** -/
theorem coclosure_of_classes2 {V0 Vall : VA} {K : KA} (hw : wf K.KR = true) {ks : List KCls}
    (hsim : ∀ k ∈ ks, SimOK K k)
    (hstep : ∀ k ∈ ks, StepP V0 (ks.map KCls.toCls) k.toCls)
    {n : ℕ} {accAll : ST} (hacc : ckAcc ks n accAll = true)
    {T : ETree} {stH : List ℕ} (hincl : ckIncl2 (kOrc V0 1 K accAll) Vall T stH = true) :
    ∀ et, WordTr Vall et → KempeCoclosure (GoodTr V0) et := by
  refine coclosure_levelsP V0 Vall (ks.map KCls.toCls) ?_ (cover_of' (inclU_of_ck2 hincl) ?_)
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    exact hstep k hk
  · intro u hu
    obtain ⟨c', hc', a, ha⟩ := low_of_mem hw hsim hacc u hu
    exact ⟨c', (List.mem_filter.1 hc').1, a, ha⟩


end FourColor.Sym.Quot

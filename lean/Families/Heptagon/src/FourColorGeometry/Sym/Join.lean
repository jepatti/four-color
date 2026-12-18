import FourColorGeometry.Sym.Quot

/-!
# Joining sparse certificates through one shared key automaton

`KA`: a shared deterministic ring-word automaton stored as a reverse edge tree. A class (`KCls`) is a small automaton
(forward edge tree) with a quotient table from the shared automaton restricted to the class's accepting states `A`.
Targets are `V0` (renamed) plus the six color copies of the shared automaton with an accepting set `accOf accT`.

* `kOrc`: the oracle for these components;
* `low_of_mem`: a word the shared automaton accepts into `accOf accT` is accepted (renamed) by a class of lower level;
* `stepP_of`: sparse certificate + forward table + backward table => the class's `StepP`;
* `cover_of`: the cover of the word automaton by `V0` and the classes.
-/

set_option linter.all false

namespace FourColor.Sym.Quot

open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse

theorem run_ren' {g : EdgePerm} {E : Edges} : ∀ (v : List Color) (p q : ℕ),
    Run E p v q → Run (renE g E) p (v.map g) q
  | [], _, _, h => h
  | c :: v, p, q, ⟨m, hm, hr⟩ => ⟨m, List.mem_map.2 ⟨(p, c, m), hm, rfl⟩, run_ren' v m q hr⟩

theorem ren_acc {g : EdgePerm} {V : VA} {u : List Color} (h : V.Acc u) : (V.ren g).Acc (u.map g) := by
  obtain ⟨s, hs, f, hf, hr⟩ := h
  exact ⟨s, hs, f, hf, run_ren' _ _ _ hr⟩

/-- a word accepted after one renaming is accepted, after any other renaming, by a renamed copy -/
theorem ren_acc_any {V : VA} {u : List Color} {a : EdgePerm} (h : V.Acc (u.map a)) (b : EdgePerm) :
    (V.ren (b * a⁻¹)).Acc (u.map b) := by
  have := ren_acc (g := b * a⁻¹) h
  rw [List.map_map] at this
  have he : (⇑(b * a⁻¹) ∘ ⇑a) = ⇑b := by funext c; simp [EdgePerm.mul_apply]
  rwa [he] at this

theorem mem_allPerms (π : EdgePerm) : π ∈ allPerms := by cases π <;> simp [allPerms]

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

def comps (V0 : VA) (h : EdgePerm) (K : KA) (acc : List ℕ) : List VA :=
  V0.ren h :: allPerms.map fun π => (K.va acc).ren π

def permOf (i : ℕ) : EdgePerm := allPerms.getD (i - 1) .e123

theorem comps_zero {V0 : VA} {h : EdgePerm} {K : KA} {acc : List ℕ} :
    (comps V0 h K acc).getD 0 VA.empty = V0.ren h := rfl

theorem comps_mid {V0 : VA} {h : EdgePerm} {K : KA} {acc : List ℕ} {i : ℕ} (h1 : 0 < i) (h7 : i < 7) :
    (comps V0 h K acc).getD i VA.empty = (K.va acc).ren (permOf i) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  all_goals rfl

theorem comps_big {V0 : VA} {h : EdgePerm} {K : KA} {acc : List ℕ} {i : ℕ} (h7 : 7 ≤ i) :
    (comps V0 h K acc).getD i VA.empty = VA.empty := by
  unfold List.getD
  rw [List.getElem?_eq_none (by simp [comps, allPerms]; omega)]
  rfl

def kOrc (V0 : VA) (h : EdgePerm) (K : KA) (accT : ST) : Orc (comps V0 h K (accOf accT)) where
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
      simp only [Nat.beq_refl, cond_true] at hh
      rw [comps_zero]
      exact List.mem_map.2 ⟨(v, h⁻¹ c, v'), edgeB_iff.1 hh, by simp⟩
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, cond_false, Bool.and_eq_true, Nat.blt_eq] at hh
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
      simp only [Nat.beq_refl, cond_true] at hh
      rw [comps_zero]
      obtain ⟨y, hy, hyv⟩ := List.any_eq_true.1 hh
      have : v = y := nbeq_iff.1 hyv
      subst this
      exact hy
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, cond_false, Bool.and_eq_true, Nat.blt_eq] at hh
      obtain ⟨h7, hh⟩ := hh
      rw [comps_mid (by omega) h7]
      exact mem_accOf hh
  hS := by
    intro i v hh
    by_cases hi : i = 0
    · subst hi
      simp only [Nat.beq_refl, cond_true] at hh
      rw [comps_zero]
      obtain ⟨s, hs, he⟩ := List.any_eq_true.1 hh
      exact ⟨s, hs, List.mem_map.2 ⟨(s, c0, v), edgeB_iff.1 he, by simp⟩⟩
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, cond_false, Bool.and_eq_true, Nat.blt_eq] at hh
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
      simp only [Nat.beq_refl, cond_true] at hh
      rw [comps_zero]
      obtain ⟨y, hy, hyv⟩ := List.any_eq_true.1 hh
      have : v = y := nbeq_iff.1 hyv
      subst this
      exact hy
    · have hb : Nat.beq i 0 = false := by
        cases hb : Nat.beq i 0 with
        | false => rfl
        | true => exact absurd (nbeq_iff.1 hb) hi
      simp only [hb, cond_false, Bool.and_eq_true, Nat.blt_eq] at hh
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
  g : EdgePerm
  /-- accepting states of the shared automaton that make up the class -/
  A : List ℕ
  tab : ST
  h : EdgePerm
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
    ∀ u, (K.va (accOf accT)).Acc u → ∃ c ∈ lower (ks.map KCls.toCls) n, ∃ a : EdgePerm, c.Vf.Acc (u.map a) := by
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

theorem stepP_of {V0 : VA} {K : KA} {cs : List Cls} {c : Cls} {accT : ST}
    {W : Edges} {G : Color → ST} {Ws Gs : List ℕ} {Wf Gf : ℕ} {T : CT} {S : AStore}
    {tabF : List (ℕ × Color × ℕ)} {tabB : ST}
    (hfwd : FwdOK c.Vf W Ws Wf tabF)
    (hchk : Sparse.Check W G Ws Wf Gs Gf T S)
    (hbwd : ckBwd (kOrc V0 c.h K accT) G Gs Gf tabB = true)
    (hgf : Gf ∉ Gs)
    (hlow : ∀ u, (K.va (accOf accT)).Acc u → ∃ c' ∈ lower cs c.lev, ∃ a : EdgePerm, c'.Vf.Acc (u.map a)) :
    StepP V0 cs c := by
  intro l hacc hc hl w hm
  obtain ⟨p, hp, hr⟩ := fwd hfwd hacc hc hl
  obtain ⟨et', hm', i, hi, hr'⟩ := Sparse.cert_sound hchk hp hr hm
  have hne : et' ≠ [] := by
    rintro rfl
    have : i = Gf := hr'
    exact hgf (this ▸ hi)
  obtain ⟨j, l', hacc', htr⟩ := bwdT hbwd hi hne hr'
  refine ⟨l', htr ▸ hm', ?_⟩
  by_cases hj : j = 0
  · subst hj
    rw [comps_zero] at hacc'
    exact ⟨V0, List.mem_cons_self, acc_ren hacc'⟩
  · by_cases h7 : j < 7
    · rw [comps_mid (by omega) h7] at hacc'
      obtain ⟨c', hc', a, ha⟩ := hlow _ (acc_ren hacc')
      rw [List.map_map] at ha
      have he : (⇑a ∘ ⇑(permOf j)⁻¹) = ⇑(a * (permOf j)⁻¹) := by funext x; simp [EdgePerm.mul_apply]
      rw [he] at ha
      refine ⟨c'.Vf.ren (c.h⁻¹ * (a * (permOf j)⁻¹)⁻¹), List.mem_cons_of_mem _ ?_, ren_acc_any ha _⟩
      exact List.mem_flatMap.2 ⟨c', hc', List.mem_map.2 ⟨_, mem_allPerms _, rfl⟩⟩
    · rw [comps_big (by omega)] at hacc'
      obtain ⟨s, hs, -⟩ := hacc'
      simp [VA.empty] at hs

/-! ### the cover -/

theorem cover_of {V0 Vall : VA} {K : KA} {cs : List Cls} {accT : ST} {tab : List (ℕ × List (ℕ × ℕ))}
    (hincl : ckIncl (kOrc V0 1 K accT) Vall tab = true)
    (hlow : ∀ u, (K.va (accOf accT)).Acc u → ∃ c' ∈ cs, ∃ a : EdgePerm, c'.Vf.Acc (u.map a)) :
    ∀ u, Vall.Acc u → ∃ B ∈ V0 :: copies cs, B.Acc u := by
  intro u hu
  obtain ⟨i, hacc⟩ := inclU_run' (inclU_of_ck hincl) hu
  by_cases hj : i = 0
  · subst hj
    rw [comps_zero] at hacc
    have := acc_ren hacc
    simp only [inv_one] at this
    have hid : u.map ⇑(1 : EdgePerm) = u := by
      conv_rhs => rw [← List.map_id u]
      congr 1
      funext x; cases x <;> rfl
    exact ⟨V0, List.mem_cons_self, hid ▸ this⟩
  · by_cases h7 : i < 7
    · rw [comps_mid (by omega) h7] at hacc
      obtain ⟨c', hc', a, ha⟩ := hlow _ (acc_ren hacc)
      rw [List.map_map] at ha
      have he : (⇑a ∘ ⇑(permOf i)⁻¹) = ⇑(a * (permOf i)⁻¹) := by funext x; simp [EdgePerm.mul_apply]
      rw [he] at ha
      have := ren_acc_any ha 1
      have hid : u.map ⇑(1 : EdgePerm) = u := by
        conv_rhs => rw [← List.map_id u]
        congr 1
        funext x; cases x <;> rfl
      rw [hid] at this
      exact ⟨_, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨c', hc', List.mem_map.2 ⟨_, mem_allPerms _, rfl⟩⟩), this⟩
    · rw [comps_big (by omega)] at hacc
      obtain ⟨s, hs, -⟩ := hacc
      simp [VA.empty] at hs

/-! ### everything together -/

/-- **The joined theorem.** Shared automaton `K` (well-formed reverse tree), classes `ks` with their quotient tables,
one `StepP` per class, and the cover table for the word automaton `Vall` (accepting tree `accAll`, every row naming
its class; `n` is any bound above all levels). -/
theorem coclosure_of_classes {V0 Vall : VA} {K : KA} (hw : wf K.KR = true) {ks : List KCls}
    (hsim : ∀ k ∈ ks, SimOK K k)
    (hstep : ∀ k ∈ ks, StepP V0 (ks.map KCls.toCls) k.toCls)
    {n : ℕ} {accAll : ST} (hacc : ckAcc ks n accAll = true)
    {tab : List (ℕ × List (ℕ × ℕ))} (hincl : ckIncl (kOrc V0 1 K accAll) Vall tab = true) :
    ∀ et, WordTr Vall et → KempeCoclosure (GoodTr V0) et := by
  refine coclosure_levelsP V0 Vall (ks.map KCls.toCls) ?_ (cover_of hincl ?_)
  · intro c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hc
    exact hstep k hk
  · intro u hu
    obtain ⟨c', hc', a, ha⟩ := low_of_mem hw hsim hacc u hu
    exact ⟨c', (List.mem_filter.1 hc').1, a, ha⟩


end FourColor.Sym.Quot

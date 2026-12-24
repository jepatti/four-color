module

public import FCT.Near.Dev
public import FCT.Place
public import FCT.Charge

@[expose] public section

/-!
# Visiting a face of a configuration in a map

`Inv`: the darts of `C` visited so far have images in the map that respect the face steps, the known edges and the
degrees of kernel faces. `visit_ok`: one more face can be added.
-/
namespace FCT.Near
open FCT.Dred FCT.Map Function

/-- the tables of `C` read from its lists -/
def fnOf (C : Conf) : Fn where
  m := C.m
  k := C.k
  n := C.nC
  i := C.ni
  e := C.eC
  F := C.face
  len := C.flen

@[simp] theorem fnOf_m (C : Conf) : (fnOf C).m = C.m := rfl
@[simp] theorem fnOf_k (C : Conf) : (fnOf C).k = C.k := rfl
@[simp] theorem fnOf_n (C : Conf) : (fnOf C).n = C.nC := rfl
@[simp] theorem fnOf_i (C : Conf) : (fnOf C).i = C.ni := rfl
@[simp] theorem fnOf_e (C : Conf) : (fnOf C).e = C.eC := rfl
@[simp] theorem fnOf_F (C : Conf) : (fnOf C).F = C.face := rfl
@[simp] theorem fnOf_len (C : Conf) : (fnOf C).len = C.flen := rfl
@[simp] theorem fnOf_f (C : Conf) : (fnOf C).f = C.fC := rfl
@[simp] theorem fnOf_inner (C : Conf) : (fnOf C).inner = C.inner := by
  funext y; simp only [Fn.inner, Conf.inner, fnOf_e, bne]; congr 1
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]

theorem has_eq (K y : ℕ) : has K y = K.testBit y := by
  show Nat.beq ((K >>> y) &&& 1) 1 = _
  rw [Nat.testBit]
  rw [show K >>> y &&& 1 = 1 &&& (K >>> y) from Nat.land_comm _ _]
  rcases (by rw [Nat.one_and_eq_mod_two]; omega : (1 &&& (K >>> y)) = 0 ∨ (1 &&& (K >>> y)) = 1) with h | h <;>
    rw [h] <;> rfl

theorem has_or (K y x : ℕ) : has (Nat.lor K (Nat.shiftLeft 1 y)) x = true ↔ has K x = true ∨ x = y := by
  rw [has_eq, has_eq]
  show (K ||| (1 <<< y)).testBit x = true ↔ _
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm (a := y)]

theorem has_or2 (K a b x : ℕ) :
    has (Nat.lor K (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b))) x = true ↔ has K x = true ∨ x = a ∨ x = b := by
  have : Nat.lor K (Nat.lor (Nat.shiftLeft 1 a) (Nat.shiftLeft 1 b)) =
      Nat.lor (Nat.lor K (Nat.shiftLeft 1 a)) (Nat.shiftLeft 1 b) := (Nat.lor_assoc _ _ _).symm
  rw [this, has_or, has_or, or_assoc]

theorem not_has_zero (y : ℕ) : ¬ has 0 y = true := by rw [has_eq]; simp

variable {C : Conf}

/-- the list is a walk along a face -/
def Steps (C : Conf) : List ℕ → Prop
  | [] => True
  | [_] => True
  | y :: x :: l => C.inner y = true ∧ x = C.fC y ∧ Steps C (x :: l)

theorem run_steps (s : ℕ) : ∀ t y, Steps C ((fnOf C).run s t y) ∧ ∀ x ∈ ((fnOf C).run s t y).head?, x = y := by
  intro t
  induction t with
  | zero => intro y; simp [Fn.run, Steps]
  | succ t ih =>
    intro y
    simp only [Fn.run, fnOf_inner, fnOf_f]
    refine ⟨?_, by simp⟩
    cases h : (C.inner y && !Nat.beq (C.fC y) s) with
    | false => simp [Steps]
    | true =>
      simp only [Bool.cond_true]
      obtain ⟨h1, h2⟩ := ih (C.fC y)
      simp only [Bool.and_eq_true] at h
      cases hr : (fnOf C).run s t (C.fC y) with
      | nil => simp [Steps]
      | cons x l => rw [hr] at h1 h2; exact ⟨h.1, h2 x (by simp), h1⟩

theorem Steps.get : ∀ {W : List ℕ}, Steps C W → ∀ i (h : i + 1 < W.length),
    C.inner W[i] = true ∧ W[i + 1] = C.fC W[i]
  | [], _, i, h => by simp at h
  | [_], _, i, h => by simp at h
  | y :: x :: l, ⟨h1, h2, h3⟩, 0, _ => ⟨h1, h2⟩
  | y :: x :: l, ⟨h1, h2, h3⟩, i + 1, h => Steps.get h3 i (by simpa using h)

theorem closes_last {s : ℕ} {ring : Bool} : ∀ {W : List ℕ}, (fnOf C).closes s ring W = true →
    ∃ h : 0 < W.length, if ring = true then C.inner (W[W.length - 1]'(by omega)) = false
      else C.inner (W[W.length - 1]'(by omega)) = true ∧ C.fC (W[W.length - 1]'(by omega)) = s
  | [], h => by simp [Fn.closes] at h
  | [y], h => by
    refine ⟨by simp, ?_⟩
    simp only [Fn.closes, fnOf_inner, fnOf_f] at h
    cases ring
    · simpa using h
    · simpa using h
  | y :: x :: l, h => by
    simp only [Fn.closes] at h
    obtain ⟨h0, hh⟩ := closes_last h
    exact ⟨by simp, by simpa using hh⟩

theorem put_ok : ∀ {W : List ℕ} {K K' : ℕ}, (fnOf C).put K W = some K' →
    W.Nodup ∧ (∀ y ∈ W, y < C.m ∧ ¬ has K y = true) ∧ ∀ y, has K' y = true ↔ has K y = true ∨ y ∈ W
  | [], K, K', h => by simp only [Fn.put, Option.some.injEq] at h; subst h; simp
  | y :: l, K, K', h => by
    simp only [Fn.put, fnOf_m] at h
    cases hc : (has K y || Nat.ble C.m y) with
    | true => simp [hc] at h
    | false =>
      simp only [hc, Bool.cond_false] at h
      obtain ⟨h1, h2, h3⟩ := put_ok h
      simp only [Bool.or_eq_false_iff] at hc
      have hlt : y < C.m := by
        have := hc.2
        by_contra hh
        rw [Nat.ble_eq_true_of_le (by omega)] at this; cases this
      refine ⟨List.nodup_cons.mpr ⟨fun hy => (h2 y hy).2 ((has_or _ _ _).mpr (Or.inr rfl)), h1⟩, ?_, fun x => ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨hlt, by simp [hc.1]⟩
        · exact ⟨(h2 x hx).1, fun hh => (h2 x hx).2 ((has_or _ _ _).mpr (Or.inl hh))⟩
      · rw [h3, has_or, List.mem_cons, or_assoc]

variable {D : Type} [DecidableEq D] [Finite D] {G : Map D}

/-- the visited part of `C` has an image `φ` in the map, `z` the hub dart -/
structure Inv (C : Conf) (G : Map D) (z : D) (st : Fn.St) (φ : ℕ → D) : Prop where
  lt : ∀ y, has st.K y = true → y < C.m
  step : ∀ y, has st.K y = true → C.inner y = true → has st.K (C.fC y) = true ∧ G.f (φ y) = φ (C.fC y)
  per : ∀ y, has st.K y = true → C.k ≤ C.face y → minimalPeriod G.f (φ y) = C.flen (C.face y)
  edge : ∀ y, has st.E y = true → C.inner y = true ∧ has st.K y = true ∧ has st.K (C.eC y) = true ∧ G.e (φ y) = φ (C.eC y)
  spoke : ∀ j d, st.S[j]? = some d → has st.K d = true ∧ φ d = G.e ((⇑G.f)^[j] z)

/-- the images of a new face: `b` belongs to the first dart of the walk `W` -/
theorem face_new (_S : C.Spec) {W : List ℕ} (hW : Steps C W) (nd : W.Nodup) (_hlt : ∀ y ∈ W, y < C.m) {b : D} {ring : Bool}
    (hlast : ∃ h : 0 < W.length, if ring = true then C.inner (W[W.length - 1]'(by omega)) = false
      else C.inner (W[W.length - 1]'(by omega)) = true ∧ C.fC (W[W.length - 1]'(by omega)) = W[0])
    (hr : ∀ y ∈ W, (C.face y < C.k ↔ ring = true))
    (hper : ring = false → minimalPeriod G.f b = W.length ∧ ∀ y ∈ W, C.flen (C.face y) = W.length) {φ : ℕ → D}
    (hφ : ∀ y ∈ W, φ y = (⇑G.f)^[W.idxOf y] b) :
    (∀ y ∈ W, C.inner y = true → C.fC y ∈ W ∧ G.f (φ y) = φ (C.fC y)) ∧
    ∀ y ∈ W, C.k ≤ C.face y → minimalPeriod G.f (φ y) = C.flen (C.face y) := by
  have hg : ∀ i (h : i < W.length), φ W[i] = (⇑G.f)^[i] b := fun i h => by
    rw [hφ _ (List.getElem_mem h), nd.idxOf_getElem]
  refine ⟨fun y hy hin => ?_, fun y hy hk => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    by_cases h1 : i + 1 < W.length
    · obtain ⟨-, h2⟩ := hW.get i h1
      rw [← h2]
      refine ⟨List.getElem_mem h1, ?_⟩
      rw [hg _ hi, hg _ h1]; exact (iterate_succ_apply' _ _ _).symm
    · obtain ⟨h0, hl⟩ := hlast
      have hi' : i = W.length - 1 := by omega
      subst hi'
      cases ring with
      | true => simp only [ite_true] at hl; rw [hl] at hin; cases hin
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hl
        rw [hl.2]
        refine ⟨List.getElem_mem h0, ?_⟩
        rw [hg _ hi, hg _ h0]
        refine (iterate_succ_apply' (⇑G.f) _ b).symm.trans ?_
        rw [show (W.length - 1).succ = W.length by omega]
        have := isPeriodicPt_minimalPeriod (⇑G.f) b
        rw [(hper rfl).1] at this; exact this
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have hf : ring = false := by
      have := (hr _ hy); cases ring
      · rfl
      · have := this.mpr rfl; omega
    rw [hg _ hi, (hper hf).2 _ hy, ← (hper hf).1]
    have := Fintype.ofFinite D
    exact FCT.Map.per_iter _ b i

theorem Steps.face (S : C.Spec) : ∀ {W : List ℕ}, Steps C W → (∀ y ∈ W, y < C.m) → ∀ y ∈ W, ∀ x ∈ W, C.face y = C.face x
  | [], _, _ => by simp
  | [_], _, _ => by simp
  | a :: b :: l, ⟨h1, h2, h3⟩, hl => by
    have ih := Steps.face S h3 (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    have hab : C.face b = C.face a := by rw [h2]; exact S.face_f a (hl a (by simp)) h1
    have : ∀ y ∈ a :: b :: l, C.face y = C.face a := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · rw [ih y hy b (by simp), hab]
    intro y hy x hx; rw [this y hy, this x hx]

theorem visit_ok (S : C.Spec) (hp : G.Plain) {z : D} {st st' : Fn.St} {φ : ℕ → D} (I : Inv C G z st φ) {q p : ℕ}
    (hq : has st.K q = true) (hin : C.inner q = true) (h : (fnOf C).visit st q (C.eC q) p = some st')
    (hper : ∀ d, (p, d) ∈ st'.P → C.k ≤ C.face (C.eC q) → minimalPeriod G.f (G.e (φ q)) = d) :
    ∃ φ', (∀ y, has st.K y = true → φ' y = φ y) ∧ Inv C G z st' φ' ∧ (∀ y, has st.K y = true → has st'.K y = true) ∧
      has st'.K (C.eC q) = true ∧ φ' (C.eC q) = G.e (φ q) ∧ st'.S = st.S ∧ (∀ c ∈ st.P, c ∈ st'.P) := by
  have hqm := I.lt q hq
  set r := C.eC q with hrdef
  simp only [Fn.visit, fnOf_F, fnOf_k, fnOf_m, fnOf_len] at h
  set ring := Nat.blt (C.face r) C.k with hring
  have hrb : ring = true ↔ C.face r < C.k := by rw [hring, Nat.blt_eq]
  set s := (bif ring then (fnOf C).back C.m r else r) with hs
  set W := (fnOf C).run s C.m s with hWd
  cases hc : (W.contains r && (fnOf C).closes s ring W && (ring || Nat.beq W.length (C.flen (C.face r)))) with
  | false => rw [hc] at h; cases h
  | true =>
  simp only [hc, Bool.cond_true] at h
  cases hput : (fnOf C).put st.K W with
  | none => simp [hput] at h
  | some K' =>
  simp only [hput, Option.some.injEq] at h
  simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.or_eq_true, Nat.beq_eq] at hc
  obtain ⟨⟨hrW, hcl⟩, hlen⟩ := hc
  obtain ⟨nd, hWlt, hK'⟩ := put_ok hput
  obtain ⟨hst, hhead⟩ := run_steps (C := C) s C.m s
  rw [← hWd] at hst hhead
  obtain ⟨h0, hlast⟩ := closes_last hcl
  have hW0 : W[0] = s := hhead _ (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0]; rfl)
  have hfc : ∀ y ∈ W, C.face y = C.face r := fun y hy => hst.face S (fun y hy => (hWlt y hy).1) y hy r hrW
  set j := W.idxOf r with hj
  set b : D := (⇑G.f.symm)^[j] (G.e (φ q)) with hb
  have hbj : (⇑G.f)^[j] b = G.e (φ q) := by
    rw [hb]; exact (Function.LeftInverse.iterate (g := ⇑G.f) (f := ⇑G.f.symm) (fun x => by simp) j) _
  have hK1 : st'.K = K' := by rw [← h]
  have hE1 : st'.E = Nat.lor st.E (Nat.lor (Nat.shiftLeft 1 q) (Nat.shiftLeft 1 r)) := by rw [← h]
  have hS1 : st'.S = st.S := by rw [← h]
  have hP1 : st'.P = bif ring then st.P else (p, W.length) :: st.P := by rw [← h]
  let φ' : ℕ → D := fun y => if y ∈ W then (⇑G.f)^[W.idxOf y] b else φ y
  have hold : ∀ y, has st.K y = true → φ' y = φ y := fun y hy => ite_eq_right (fun hh => (hWlt y hh).2 hy)
  have hnew : ∀ y ∈ W, φ' y = (⇑G.f)^[W.idxOf y] b := fun y hy => ite_eq_left hy
  have hr' : φ' r = G.e (φ q) := by rw [hnew r hrW]; exact hbj
  have hKr : has st'.K r = true := by rw [hK1, hK']; exact Or.inr hrW
  have hKo : ∀ y, has st.K y = true → has st'.K y = true := fun y hy => by rw [hK1, hK']; exact Or.inl hy
  have hrq : C.eC r = q := S.ee q hqm
  obtain ⟨n1, n2⟩ := face_new S (b := b) (φ := φ') (ring := ring) hst nd (fun y hy => (hWlt y hy).1)
    ⟨h0, by rw [hW0]; exact hlast⟩ (fun y hy => by rw [hfc y hy, hrb])
    (fun hf => by
      have hj0 : j = 0 := by
        have : r = W[0] := by rw [hW0, hs, hf]; rfl
        rw [hj, this]; exact nd.idxOf_getElem 0 h0
      have hbe : b = G.e (φ q) := by rw [← hbj, hj0]; rfl
      refine ⟨?_, fun y hy => ?_⟩
      · rw [hbe]
        refine hper _ (by rw [hP1, hf]; simp) ?_
        by_contra hh; rw [hrb.mpr (by omega)] at hf; cases hf
      · rcases hlen with hl | hl
        · rw [hf] at hl; cases hl
        · rw [hfc y hy, hl]) hnew
  refine ⟨φ', hold, ?_, hKo, hKr, hr', hS1, ?_⟩
  · refine ⟨fun y hy => ?_, fun y hy hy' => ?_, fun y hy hk => ?_, fun y hy => ?_, fun i d hd => ?_⟩
    · rw [hK1, hK'] at hy
      exact hy.elim (I.lt y) (fun hh => (hWlt y hh).1)
    · rw [hK1, hK'] at hy
      rcases hy with hy | hy
      · obtain ⟨h1, h2⟩ := I.step y hy hy'
        exact ⟨hKo _ h1, by rw [hold y hy, hold _ h1, h2]⟩
      · obtain ⟨h1, h2⟩ := n1 y hy hy'
        exact ⟨by rw [hK1, hK']; exact Or.inr h1, h2⟩
    · rw [hK1, hK'] at hy
      rcases hy with hy | hy
      · rw [hold y hy]; exact I.per y hy hk
      · exact n2 y hy hk
    · rw [hE1, has_or2] at hy
      rcases hy with hy | rfl | rfl
      · obtain ⟨h0', h1, h2, h3⟩ := I.edge y hy
        exact ⟨h0', hKo _ h1, hKo _ h2, by rw [hold y h1, hold _ h2, h3]⟩
      · exact ⟨hin, hKo _ hq, hKr, by rw [hold _ hq, hr']⟩
      · refine ⟨inner_eC S hqm hin, hKr, by rw [hrq]; exact hKo _ hq, ?_⟩
        rw [hrq, hr', hold _ hq]; exact (hp _).1
    · rw [hS1] at hd
      obtain ⟨h1, h2⟩ := I.spoke i d hd
      exact ⟨hKo _ h1, by rw [hold _ h1, h2]⟩
  · intro x hx; rw [hP1]; cases ring
    · exact List.mem_cons_of_mem _ hx
    · exact hx

theorem visit_mono {c : Fn} {st st' : Fn.St} {q r p : ℕ} (h : c.visit st q r p = some st') : ∀ x ∈ st.P, x ∈ st'.P := by
  simp only [Fn.visit] at h
  rw [Bool.cond_eq_ite] at h
  split at h
  · split at h
    · cases h
    · cases h
      intro x hx
      simp only
      cases Nat.blt (c.F r) c.k
      · exact List.mem_cons_of_mem _ hx
      · exact hx
  · cases h
end FCT.Near

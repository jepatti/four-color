module

public import Mathlib.Data.List.Infix
public import FCT.Bulk.Round
public import FCT.Bulk.Words
public import FCT.Dred

@[expose] public section

/-!
# From ring vectors to words: Kempe closedness gives `KOne`

A ring vector `v` (length `n + 1`, colors `< 4`, proper) has the word `dI v n` of its difference
digits. For color 1 the positions fall into cyclic runs separated by the digits `≠ 1`; an
admissible partition `B` gives a min-form non-crossing labeling of the A-runs (`lamL`), and every
union of the classes of that labeling (A-runs by label, B-runs by signature) is constant on the
blocks of `B` (`key_of_rel`). So the word of every flip in the generated group is the word of a
flip constant on `B` (`kone_of_kclosed`).
-/

namespace FCT.Bulk

open FCT.Dred

/-- Word of the difference digits of `v` (digit `q` = `v (q+1) ⊕ v q`, code minus one). -/
def dI (v : List ℕ) (n : ℕ) : ℕ := fromDigits (fun q => (Dred.get v (q + 1) ^^^ Dred.get v q) - 1) n

theorem xor_lt4 {x y : ℕ} (hx : x < 4) (hy : y < 4) : x ^^^ y < 4 := by
  have H : ∀ a b : Fin 4, a.val ^^^ b.val < 4 := by decide
  exact H ⟨x, hx⟩ ⟨y, hy⟩

theorem typ_step : ∀ x, x < 4 → ∀ y, y < 4 → ∀ z, z < 4 → x ^^^ y ≠ 0 →
    (((x ^^^ z = 0 ∨ x ^^^ z = 1) ↔ (y ^^^ z = 0 ∨ y ^^^ z = 1)) ↔ x ^^^ y = 1) := by
  have H : ∀ x y z : Fin 4, x.val ^^^ y.val ≠ 0 →
      (((x.val ^^^ z.val = 0 ∨ x.val ^^^ z.val = 1) ↔ (y.val ^^^ z.val = 0 ∨ y.val ^^^ z.val = 1)) ↔
        x.val ^^^ y.val = 1) := by decide
  intro x hx y hy z hz h
  exact H ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ h

section ring

variable {v : List ℕ} {n : ℕ} (hk : v.length = n + 1) (hv : ∀ d ∈ v, d < 4)
  (hp : ∀ p, 1 ≤ p → p ≤ n → get v p ^^^ get v (p - 1) ≠ 0)
  (hp0 : get v 0 ^^^ get v n ≠ 0)

include hv in
theorem get_lt4 (t : ℕ) : Dred.get v t < 4 := by
  unfold Dred.get; rw [List.getD_eq_getElem?_getD]
  cases h' : v[t]? with
  | none => simp
  | some d => simp only [Option.getD_some]; exact hv d (List.mem_of_getElem? h')

include hv hp in
theorem digit_dI {q : ℕ} (hq : q < n) : digit (dI v n) q = (get v (q + 1) ^^^ get v q) - 1 := by
  unfold dI
  have hf : ∀ q', ((fun q => (get v (q + 1) ^^^ get v q) - 1) q') < 3 := by
    intro q'
    have := xor_lt4 (get_lt4 hv (q' + 1)) (get_lt4 hv q')
    show (get v (q' + 1) ^^^ get v q') - 1 < 3
    omega
  exact digit_fromDigits _ hf n q hq

include hv hp in
theorem digit_dI_zero {q : ℕ} (hq : q < n) : digit (dI v n) q = 0 ↔ get v (q + 1) ^^^ get v q = 1 := by
  rw [digit_dI hv hp hq]
  have h0 := hp (q + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h0
  omega

include hv hp in
theorem dI_lt : dI v n < 3 ^ n := by
  unfold dI
  exact fromDigits_lt _ (fun q' => by
    have := xor_lt4 (get_lt4 hv (q' + 1)) (get_lt4 hv q'); omega) n

include hv hp in
/-- Type of position `p` for color 1 is the parity of the count of digits `≠ 1` before it. -/
theorem typ_cnt : ∀ p, p ≤ n → typ v 1 p = decide (cnt (dI v n) p % 2 = 0)
  | 0, _ => by simp [typ, cnt]
  | p + 1, hpn => by
    have ih := typ_cnt p (by omega)
    have hs := typ_step _ (get_lt4 hv (p + 1)) _ (get_lt4 hv p) _ (get_lt4 hv 0)
      (by have := hp (p + 1) (by omega) hpn; simpa using this)
    have hz := digit_dI_zero hv hp (show p < n by omega)
    have hc : cnt (dI v n) (p + 1) = cnt (dI v n) p + (if digit (dI v n) p = 0 then 0 else 1) := rfl
    unfold typ at ih ⊢
    rw [Bool.eq_iff_iff] at ih ⊢
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ih ⊢
    rw [hc]
    by_cases h1 : Dred.get v (p + 1) ^^^ Dred.get v p = 1
    · rw [ite_eq_left (hz.mpr h1)]; simp only [add_zero]; rw [← ih]; exact hs.mpr h1
    · rw [ite_eq_right (fun h => h1 (hz.mp h))]
      have e := fun h => h1 (hs.mp h)
      omega

include hv hp hp0 in
/-- The closing digit is `1` iff the number of other digits `≠ 1` is even. -/
theorem e0_iff : get v 0 ^^^ get v n = 1 ↔ cnt (dI v n) n % 2 = 0 := by
  have hs := typ_step _ (get_lt4 hv 0) _ (get_lt4 hv n) _ (get_lt4 hv 0) hp0
  have ht := typ_cnt hv hp n le_rfl
  unfold typ at ht
  rw [← hs]
  simp only [Nat.xor_self, true_or, true_iff]
  rw [Bool.eq_iff_iff] at ht
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ht
  exact ht

end ring

/-! ### Runs and their representatives (generic in the word) -/

/-- Cyclic run index of position `p`. -/
def rho (i n p : ℕ) : ℕ := cnt i p % (2 * mOf (cnt i n))

theorem cnt_ivt (i : ℕ) : ∀ t r, r ≤ cnt i t → ∃ p, p ≤ t ∧ cnt i p = r
  | 0, r, h => ⟨0, le_rfl, by simp [cnt] at h ⊢; omega⟩
  | t + 1, r, h => by
    by_cases h' : r ≤ cnt i t
    · obtain ⟨p, hp, e⟩ := cnt_ivt i t r h'
      exact ⟨p, by omega, e⟩
    · refine ⟨t + 1, le_rfl, ?_⟩
      simp only [cnt] at h ⊢; split_ifs at h ⊢ <;> omega

theorem lt_of_cnt_lt {i p p' : ℕ} (h : cnt i p < cnt i p') : p < p' := by
  by_contra h'
  have := cnt_mono i (show p' ≤ p by omega)
  omega

open Classical in
/-- First position with count `r`. -/
noncomputable def rpos (i n r : ℕ) : ℕ := if h : ∃ p, p ≤ n ∧ cnt i p = r then Nat.find h else 0

theorem rpos_spec {i n r : ℕ} (hr : r ≤ cnt i n) : rpos i n r ≤ n ∧ cnt i (rpos i n r) = r := by
  classical
  have h := cnt_ivt i n r hr
  unfold rpos; rw [dite_eq_left h]
  exact Nat.find_spec h

theorem rpos_lt {i n r r' : ℕ} (h : r < r') (hr' : r' ≤ cnt i n) : rpos i n r < rpos i n r' := by
  apply lt_of_cnt_lt
  rw [(rpos_spec (by omega)).2, (rpos_spec hr').2]; exact h

theorem mod_cases {a b M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (h : a % M = b % M) :
    a = b ∨ (a = 0 ∧ b = M) ∨ (a = M ∧ b = 0) := by
  rcases Nat.lt_or_ge a M with ha' | ha' <;> rcases Nat.lt_or_ge b M with hb' | hb'
  · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h; omega
  · have : b = M := by omega
    subst this; rw [Nat.mod_eq_of_lt ha', Nat.mod_self] at h; omega
  · have : a = M := by omega
    subst this; rw [Nat.mod_eq_of_lt hb', Nat.mod_self] at h; omega
  · omega

theorem any_congr' {α : Type} {p q : α → Bool} : ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons]
    rw [h a (by simp), any_congr' l (fun x hx => h x (by simp [hx]))]

/-- Signature values agree when no block straddles the gap `(g, g']`. -/
theorem svalB_congr (l : List ℕ) {g g' L : ℕ} (hgg : g ≤ g')
    (h : ∀ J0 J, J0 < l.length → J < l.length → g < J0 → J0 ≤ g' → ¬(g < J ∧ J ≤ g') →
      l.getD J0 0 = L → l.getD J 0 = L → False) : svalB l g L = svalB l g' L := by
  unfold svalB
  by_cases hin : ∃ J0, J0 < l.length ∧ g < J0 ∧ J0 ≤ g' ∧ l.getD J0 0 = L
  · obtain ⟨J0, h0, h1, h2, h3⟩ := hin
    have hall : ∀ J, J < l.length → l.getD J 0 = L → g < J ∧ J ≤ g' := by
      intro J hJ e; by_contra hc; exact h J0 J h0 hJ h1 h2 hc h3 e
    have e1 : (List.range l.length).any (fun J => decide (J ≤ g) && l.getD J 0 == L) = false := by
      rw [List.any_eq_false]; intro J hJ; rw [List.mem_range] at hJ
      intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have := hall J hJ hc.2; omega
    have e2 : (List.range l.length).any (fun J => decide (g' < J) && l.getD J 0 == L) = false := by
      rw [List.any_eq_false]; intro J hJ; rw [List.mem_range] at hJ
      intro hc; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      have := hall J hJ hc.2; omega
    rw [e1, e2]; simp
  · have hiff : ∀ J ∈ List.range l.length, l.getD J 0 = L → (J ≤ g ↔ J ≤ g') := by
      intro J hJ e; rw [List.mem_range] at hJ
      constructor
      · intro; omega
      · intro hJg; by_contra hc; exact hin ⟨J, hJ, by omega, hJg, e⟩
    have p1 : ∀ J ∈ List.range l.length,
        (decide (J ≤ g) && l.getD J 0 == L) = (decide (J ≤ g') && l.getD J 0 == L) := by
      intro J hJ
      by_cases e : l.getD J 0 = L
      · have := hiff J hJ e; simp only [e, beq_self_eq_true, Bool.and_true]
        exact decide_eq_decide.mpr this
      · have : (l.getD J 0 == L) = false := by simpa using e
        rw [this]; simp
    have p2 : ∀ J ∈ List.range l.length,
        (decide (g < J) && l.getD J 0 == L) = (decide (g' < J) && l.getD J 0 == L) := by
      intro J hJ
      by_cases e : l.getD J 0 = L
      · have := hiff J hJ e; simp only [e, beq_self_eq_true, Bool.and_true]
        exact decide_eq_decide.mpr (by omega)
      · have : (l.getD J 0 == L) = false := by simpa using e
        rw [this]; simp
    rw [any_congr' _ p1, any_congr' _ p2, List.filter_congr p1]

theorem sigC_congr (l : List ℕ) {g g' : ℕ} (h : ∀ L, svalB l g L = svalB l g' L) :
    sigC l g = sigC l g' := by
  unfold sigC
  congr 1
  funext L acc
  rw [h L]

/-! ### Labelling of the A-runs read off a partition -/

/-- Relation between A-run indices: their first positions are related. -/
def Brun (B : ℕ → ℕ → Prop) (i n : ℕ) : ℕ → ℕ → Prop :=
  fun J J' => B (rpos i n (2 * J)) (rpos i n (2 * J'))

theorem brun_equiv {B : ℕ → ℕ → Prop} (hB : Equivalence B) (i n : ℕ) : Equivalence (Brun B i n) :=
  ⟨fun _ => hB.refl _, hB.symm, hB.trans⟩

/-- Min-form labeling of the `m` A-runs. -/
noncomputable def lamL (B : ℕ → ℕ → Prop) (hB : Equivalence B) (i n : ℕ) : List ℕ :=
  (List.range (mOf (cnt i n))).map (canon (Brun B i n) (brun_equiv hB i n))

theorem lamL_getD {B : ℕ → ℕ → Prop} (hB : Equivalence B) {i n J : ℕ} (hJ : J < mOf (cnt i n)) :
    (lamL B hB i n).getD J 0 = canon (Brun B i n) (brun_equiv hB i n) J :=
  get_map_range _ hJ

theorem lamL_length {B : ℕ → ℕ → Prop} (hB : Equivalence B) (i n : ℕ) :
    (lamL B hB i n).length = mOf (cnt i n) := by simp [lamL]

section vec

variable {v : List ℕ} {n : ℕ} (hk : v.length = n + 1) (hv : ∀ d ∈ v, d < 4)
  (hp : ∀ p, 1 ≤ p → p ≤ n → Dred.get v p ^^^ Dred.get v (p - 1) ≠ 0)
  (hp0 : Dred.get v 0 ^^^ Dred.get v n ≠ 0) {B : ℕ → ℕ → Prop} (hA : Adm v 1 B)

include hk hv hp hA in
theorem rel_same_cnt {p : ℕ} : ∀ p', p ≤ p' → p' ≤ n → cnt (dI v n) p = cnt (dI v n) p' → B p p'
  | 0, h1, _, _ => by rw [Nat.le_zero.mp h1]; exact hA.equiv.refl _
  | t + 1, h1, h2, h3 => by
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · rw [e]; exact hA.equiv.refl _
    · have m1 := cnt_mono (dI v n) (show p ≤ t by omega)
      have m2 : cnt (dI v n) (t + 1) = cnt (dI v n) t + (if digit (dI v n) t = 0 then 0 else 1) := rfl
      have hz : digit (dI v n) t = 0 := by
        by_contra hc; rw [ite_eq_right hc] at m2; omega
      have hx := (digit_dI_zero hv hp (show t < n by omega)).mp hz
      have hB := hA.edge t (by omega) hx
      exact hA.equiv.trans (rel_same_cnt t (by omega) (by omega) (by rw [m2, ite_eq_left hz] at h3; omega))
        (hA.equiv.symm hB)

theorem two_mOf (j : ℕ) : 2 * mOf j = j ∨ (2 * mOf j = j + 1 ∧ j % 2 = 1) := by
  unfold mOf; omega

include hk hv hp hp0 hA in
theorem rel_same_rho {p p' : ℕ} (hpn : p ≤ n) (hp'n : p' ≤ n)
    (h : rho (dI v n) n p = rho (dI v n) n p') : B p p' := by
  have c1 := cnt_mono (dI v n) hpn
  have c2 := cnt_mono (dI v n) hp'n
  have hM := two_mOf (cnt (dI v n) n)
  unfold rho at h
  have same : ∀ a b, a ≤ n → b ≤ n → cnt (dI v n) a = cnt (dI v n) b → B a b := by
    intro a b ha hb e
    rcases le_total a b with hab | hab
    · exact rel_same_cnt hk hv hp hA b hab hb e
    · exact hA.equiv.symm (rel_same_cnt hk hv hp hA a hab ha e.symm)
  have wrap : ∀ a b, a ≤ n → b ≤ n → cnt (dI v n) a = 0 → cnt (dI v n) b = 2 * mOf (cnt (dI v n) n) →
      B a b := by
    intro a b ha hb ea eb
    have := cnt_mono (dI v n) hb
    have hjn : cnt (dI v n) n = 2 * mOf (cnt (dI v n) n) := by omega
    have hev : cnt (dI v n) n % 2 = 0 := by omega
    have he0 := (e0_iff hv hp hp0).mpr hev
    have hw := hA.wrap (by omega) (by rw [hk, Nat.add_sub_cancel]; exact he0)
    rw [hk, Nat.add_sub_cancel] at hw
    have h0 : B a 0 := same a 0 ha (Nat.zero_le _) (by rw [ea]; rfl)
    have hn : B n b := same n b le_rfl hb (by omega)
    exact hA.equiv.trans h0 (hA.equiv.trans hw hn)
  rcases mod_cases (by omega) (by omega) h with e | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact same p p' hpn hp'n e
  · exact wrap p p' hpn hp'n e1 e2
  · exact hA.equiv.symm (wrap p' p hp'n hpn e2 e1)

include hk hA in
theorem minNC_lamL : MinNC (lamL B hA.equiv (dI v n) n) := by
  set i := dI v n
  have hM := two_mOf (cnt i n)
  have hjn := cnt_mono i (le_refl n)
  refine ⟨fun J hJ => ?_, fun a b c d hab hbc hcd hd h1 h2 => ?_⟩
  · rw [lamL_length] at hJ
    rw [lamL_getD _ hJ]
    have hle := canon_le (Brun B i n) (brun_equiv hA.equiv i n) J
    refine ⟨hle, ?_⟩
    rw [lamL_getD _ (by omega), canon_canon]
  · rw [lamL_length] at hd
    rw [lamL_getD _ (by omega), lamL_getD _ (by omega)] at h1 h2 ⊢
    have r1 := rel_of_canon_eq _ _ h1
    have r2 := rel_of_canon_eq _ _ h2
    apply canon_eq_of
    have hdj : 2 * d ≤ cnt i n := by omega
    have := hA.noncross _ _ _ _ (rpos_lt (by omega) (by omega)) (rpos_lt (by omega) (by omega))
      (rpos_lt (by omega) hdj) (by rw [hk]; have := (rpos_spec hdj).1; omega) r1 r2
    exact this

include hk hv hp hp0 hA in
/-- Related positions have runs of the same class key. -/
theorem key_rel {p p' : ℕ} (hpn : p ≤ n) (hp'n : p' ≤ n) (h : B p p') (hj : 1 ≤ cnt (dI v n) n) :
    clsKey (lamL B hA.equiv (dI v n) n) (rho (dI v n) n p) =
      clsKey (lamL B hA.equiv (dI v n) n) (rho (dI v n) n p') := by
  set i := dI v n with hi
  set j := cnt i n with hjdef
  set M := 2 * mOf j with hMdef
  have hM := two_mOf j
  have hMpos : 0 < M := by omega
  have c1 := cnt_mono i hpn
  have c2 := cnt_mono i hp'n
  have ty := typ_eq hA hv (by norm_num) (show p < v.length by omega) (show p' < v.length by omega) h
  rw [typ_cnt hv hp p hpn, typ_cnt hv hp p' hp'n] at ty
  have par : cnt i p % 2 = cnt i p' % 2 := by
    by_cases e : cnt i p % 2 = 0
    · have : decide (cnt i p' % 2 = 0) = true := by rw [← ty]; simpa using e
      simp at this; omega
    · have : decide (cnt i p' % 2 = 0) = false := by rw [← ty]; simpa using e
      simp at this; omega
  have rpar : ∀ x, rho i n x % 2 = cnt i x % 2 := by
    intro x; unfold rho
    exact Nat.mod_mod_of_dvd _ (by rw [← hMdef]; exact ⟨mOf j, rfl⟩)
  have rlt : ∀ x, rho i n x < M := fun x => Nat.mod_lt _ hMpos
  have hlen := lamL_length hA.equiv i n
  rw [← hjdef] at hlen
  unfold clsKey
  by_cases ev : cnt i p % 2 = 0
  · have e1 : rho i n p % 2 = 0 := by rw [rpar]; exact ev
    have e2 : rho i n p' % 2 = 0 := by rw [rpar]; omega
    rw [ite_eq_left e1, ite_eq_left e2]
    set r := rho i n p
    set r' := rho i n p'
    have hr := rlt p
    have hr' := rlt p'
    rw [lamL_getD _ (show r / 2 < mOf j by omega), lamL_getD _ (show r' / 2 < mOf j by omega)]
    apply canon_eq_of
    unfold Brun
    rw [show 2 * (r / 2) = r by omega, show 2 * (r' / 2) = r' by omega]
    have tor : ∀ x y, x ≤ n → rho i n x = y → y < M → B (rpos i n y) x := by
      intro x y hx e hy
      have hy' : y ≤ j := by
        have : y ≤ cnt i x := by rw [← e]; exact Nat.mod_le _ _
        omega
      obtain ⟨s1, s2⟩ := rpos_spec hy'
      apply rel_same_rho hk hv hp hp0 hA s1 hx
      rw [e]; unfold rho; rw [s2, ← hjdef, ← hMdef, Nat.mod_eq_of_lt hy]
    exact hA.equiv.trans (tor p r hpn rfl hr) (hA.equiv.trans h (hA.equiv.symm (tor p' r' hp'n rfl hr')))
  · have e1 : ¬ rho i n p % 2 = 0 := by rw [rpar]; exact ev
    have e2 : ¬ rho i n p' % 2 = 0 := by rw [rpar]; omega
    rw [ite_eq_right e1, ite_eq_right e2]
    congr 1
    have rodd : ∀ x, x ≤ n → cnt i x % 2 = 1 → rho i n x = cnt i x := by
      intro x hx hodd
      unfold rho
      have := cnt_mono i hx
      apply Nat.mod_eq_of_lt
      rw [← hjdef]; omega
    rw [rodd p hpn (by omega), rodd p' hp'n (by omega)]
    -- one direction, then symmetry
    have side : ∀ x y, x ≤ n → y ≤ n → B x y → cnt i x % 2 = 1 → cnt i y % 2 = 1 →
        cnt i x ≤ cnt i y → sigC (lamL B hA.equiv i n) (cnt i x / 2) =
          sigC (lamL B hA.equiv i n) (cnt i y / 2) := by
      intro x y hx hy hxy ox oy hle
      have cx := cnt_mono i hx
      have cy := cnt_mono i hy
      rcases Nat.eq_or_lt_of_le hle with e | hlt
      · rw [e]
      apply sigC_congr
      intro L
      apply svalB_congr _ (by omega)
      intro J0 J hJ0 hJ h1 h2 h3 e0 e
      rw [hlen] at hJ0 hJ
      rw [lamL_getD _ hJ0] at e0
      rw [lamL_getD _ hJ] at e
      have hrel : B (rpos i n (2 * J0)) (rpos i n (2 * J)) :=
        rel_of_canon_eq (Brun B i n) (brun_equiv hA.equiv i n) (e0.trans e.symm)
      have hJ0j : 2 * J0 ≤ j := by omega
      have hJj : 2 * J ≤ j := by omega
      obtain ⟨a1, a2⟩ := rpos_spec hJ0j
      obtain ⟨b1, b2⟩ := rpos_spec hJj
      have xr0 : x < rpos i n (2 * J0) := lt_of_cnt_lt (by rw [a2]; omega)
      have r0y : rpos i n (2 * J0) < y := lt_of_cnt_lt (by rw [a2]; omega)
      have tx : typ v 1 x = false := by rw [typ_cnt hv hp x hx]; simp; omega
      have t0 : typ v 1 (rpos i n (2 * J0)) = true := by rw [typ_cnt hv hp _ a1, a2]; simp
      have t1 : typ v 1 (rpos i n (2 * J)) = true := by rw [typ_cnt hv hp _ b1, b2]; simp
      rcases Nat.lt_or_ge (cnt i x / 2) J with _ | _
      all_goals first
        | (have hJg : J ≤ cnt i x / 2 := by omega
           have r1x : rpos i n (2 * J) < x := lt_of_cnt_lt (by rw [b2]; omega)
           have := hA.noncross _ _ _ _ r1x xr0 r0y (by omega) (hA.equiv.symm hrel) hxy
           have := typ_eq hA hv (by norm_num) (show rpos i n (2 * J) < v.length by omega)
             (show x < v.length by omega) this
           rw [t1, tx] at this; exact absurd this (by simp))
        | (have hJg : cnt i y / 2 < J := by omega
           have yr1 : y < rpos i n (2 * J) := lt_of_cnt_lt (by rw [b2]; omega)
           have := hA.noncross _ _ _ _ xr0 r0y yr1 (by omega) hxy hrel
           have := typ_eq hA hv (by norm_num) (show x < v.length by omega)
             (show rpos i n (2 * J0) < v.length by omega) this
           rw [tx, t0] at this; exact absurd this (by simp))
    rcases le_total (cnt i p) (cnt i p') with hle | hle
    · exact side p p' hpn hp'n h (by omega) (by omega) hle
    · exact (side p' p hp'n hpn (hA.equiv.symm h) (by omega) (by omega) hle).symm

/-! ### Flips of color 1 and their words -/

theorem flip_fin : ∀ x y : Fin 4, ∀ a b : Bool, x.val ^^^ y.val ≠ 0 → (x.val ^^^ y.val = 1 → a = b) →
    ((if a then x.val ^^^ 1 else x.val) ^^^ (if b then y.val ^^^ 1 else y.val)) - 1 =
      if (x.val ^^^ y.val) - 1 ≠ 0 ∧ a ≠ b then swapc ((x.val ^^^ y.val) - 1) else (x.val ^^^ y.val) - 1 := by
  decide

include hv in
theorem get_flipL_lt4 (S : ℕ → Bool) (t : ℕ) : Dred.get (flipL v 1 S) t < 4 := by
  by_cases ht : t < v.length
  · rw [get_flipL ht]
    split_ifs
    · exact xor_lt4 (get_lt4 hv t) (by norm_num)
    · exact get_lt4 hv t
  · unfold Dred.get
    rw [List.getD_eq_default _ _ (by rw [flipL_length]; omega)]; norm_num

theorem digit_dI' {w : List ℕ} (hg : ∀ t, Dred.get w t < 4) {q : ℕ} (hq : q < n) :
    digit (dI w n) q = (Dred.get w (q + 1) ^^^ Dred.get w q) - 1 := by
  unfold dI
  exact digit_fromDigits _ (fun q' => by have := xor_lt4 (hg (q' + 1)) (hg q'); omega) n q hq

theorem dI_lt' {w : List ℕ} (hg : ∀ t, Dred.get w t < 4) : dI w n < 3 ^ n := by
  unfold dI
  exact fromDigits_lt _ (fun q' => by have := xor_lt4 (hg (q' + 1)) (hg q'); omega) n

include hk hv hp in
theorem flip_digit (S : ℕ → Bool)
    (hS : ∀ q < n, Dred.get v (q + 1) ^^^ Dred.get v q = 1 → S (q + 1) = S q) {q : ℕ} (hq : q < n) :
    digit (dI (flipL v 1 S) n) q = if digit (dI v n) q ≠ 0 ∧ S (q + 1) ≠ S q
      then swapc (digit (dI v n) q) else digit (dI v n) q := by
  rw [digit_dI' (get_flipL_lt4 hv S) hq, digit_dI hv hp hq, get_flipL (by omega), get_flipL (by omega)]
  have h0 := hp (q + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h0
  exact flip_fin ⟨_, get_lt4 hv (q + 1)⟩ ⟨_, get_lt4 hv q⟩ (S (q + 1)) (S q) h0 (hS q hq)

include hk hv hp in
theorem cnt_flip (S : ℕ → Bool)
    (hS : ∀ q < n, Dred.get v (q + 1) ^^^ Dred.get v q = 1 → S (q + 1) = S q) {r : ℕ} (hr : r ≤ n) :
    cnt (dI (flipL v 1 S) n) r = cnt (dI v n) r := by
  apply cnt_congr r
  intro q hq
  rw [flip_digit hk hv hp S hS (by omega)]
  split_ifs
  · exact swapc_eq_zero
  · exact Iff.rfl

theorem tog_core {d : ℕ} (hd : d < 3) (a b c e : Bool) (Q P : Prop) [Decidable Q] [Decidable P]
    (hQ : Q) (hP : d ≠ 0 → (P ↔ e ≠ c)) :
    (if Q ∧ (if d ≠ 0 ∧ a ≠ b then swapc d else d) ≠ 0 ∧ P
      then swapc (if d ≠ 0 ∧ a ≠ b then swapc d else d) else (if d ≠ 0 ∧ a ≠ b then swapc d else d)) =
    (if d ≠ 0 ∧ (a ^^ c) ≠ (b ^^ e) then swapc d else d) := by
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
  · simp
  · have := hP (by decide)
    by_cases hp : P <;> cases a <;> cases b <;> cases c <;> cases e <;> simp_all [swapc]
  · have := hP (by decide)
    by_cases hp : P <;> cases a <;> cases b <;> cases c <;> cases e <;> simp_all [swapc]

include hk hv hp in
/-- The generator of a class acts on words as the flip of the union of its runs. -/
theorem tog_flip (hj : 1 ≤ cnt (dI v n) n) (ks : List ℕ) (K : ℕ) (S0 : ℕ → Bool)
    (hS0 : ∀ q < n, Dred.get v (q + 1) ^^^ Dred.get v q = 1 → S0 (q + 1) = S0 q) :
    gW n (cnt (dI v n) n) (tglK (mOf (cnt (dI v n) n)) ks K) (dI (flipL v 1 S0) n) =
      dI (flipL v 1 (fun p => S0 p ^^ (ks.getD (rho (dI v n) n p) 0 == K))) n := by
  set i := dI v n with hi
  set j := cnt i n with hjdef
  have hM := two_mOf j
  set R : ℕ → Bool := fun p => (ks.getD (rho i n p) 0 == K) with hR
  have hS' : ∀ q < n, Dred.get v (q + 1) ^^^ Dred.get v q = 1 →
      (S0 (q + 1) ^^ R (q + 1)) = (S0 q ^^ R q) := by
    intro q hq hx
    have hz := (digit_dI_zero hv hp hq).mpr hx
    have : cnt i (q + 1) = cnt i q := by
      show cnt i q + (if digit i q = 0 then 0 else 1) = cnt i q; rw [ite_eq_left hz]; rfl
    simp only [hR, rho, this, hS0 q hq hx]
  apply eq_of_digits n _ _ (gW_lt _ (dI_lt' (get_flipL_lt4 hv S0))) (dI_lt' (get_flipL_lt4 hv _))
  intro q hq
  rw [digit_gW hq, cnt_flip hk hv hp S0 hS0 le_rfl, cnt_flip hk hv hp S0 hS0 (by omega : q ≤ n),
    flip_digit hk hv hp S0 hS0 hq, flip_digit hk hv hp _ hS' hq]
  have hd := digit_lt i q
  apply tog_core hd _ _ _ _ _ _ hjdef.symm
  intro hz
  rw [count_tglK]
  have hc1 : cnt i (q + 1) = cnt i q + 1 := by
    show cnt i q + (if digit i q = 0 then 0 else 1) = _; rw [ite_eq_right hz]
  have hcn := cnt_mono i (show q + 1 ≤ n by omega)
  have hM2 : 0 < 2 * mOf j := by omega
  have rq : rho i n q = cnt i q := by
    unfold rho; rw [← hjdef]; exact Nat.mod_eq_of_lt (by omega)
  have rq1 : rho i n (q + 1) = (cnt i q + 1) % (2 * mOf j) := by
    unfold rho; rw [← hjdef, hc1]
  have hle : cnt i q + 1 ≤ 2 * mOf j := by omega
  show _ ↔ (ks.getD (rho i n q) 0 == K) ≠ (ks.getD (rho i n (q + 1)) 0 == K)
  rw [rq, rq1, Nat.add_sub_cancel]
  constructor
  · exact fun h => h.2.2
  · exact fun h => ⟨Nat.le_add_left 1 _, hle, h⟩

end vec

/-! ### Kempe closedness gives the word-level hypothesis -/

/-- Proper ring vectors of length `n + 1`. -/
def RingVec (n : ℕ) (v : List ℕ) : Prop :=
  v.length = n + 1 ∧ (∀ d ∈ v, d < 4) ∧
  (∀ p, 1 ≤ p → p ≤ n → Dred.get v p ^^^ Dred.get v (p - 1) ≠ 0) ∧ Dred.get v 0 ^^^ Dred.get v n ≠ 0

/-- Words of a set of ring vectors. -/
def wordsOf (n : ℕ) (Λ : List ℕ → Prop) : ℕ → Prop := fun i => ∃ v, Λ v ∧ dI v n = i

/-- `S` is a union of blocks of `B`, as far as the positions of `v` go. -/
def IsUnion (v : List ℕ) (B : ℕ → ℕ → Prop) (S : ℕ → Bool) : Prop := ∀ a b, a < v.length → b < v.length → B a b → S a = S b

theorem IsUnion.xor {v : List ℕ} {B : ℕ → ℕ → Prop} {S R : ℕ → Bool} (hS : IsUnion v B S) (hR : IsUnion v B R) :
    IsUnion v B fun p => S p ^^ R p := fun a b ha hb hab => congrArg₂ Bool.xor (hS a b ha hb hab) (hR a b ha hb hab)

/-- Toggling the edges `T` amounts to flipping some union of blocks, whatever has been flipped before. -/
def Flips (n : ℕ) (v : List ℕ) (B : ℕ → ℕ → Prop) (T : List ℕ) : Prop :=
  ∃ R, IsUnion v B R ∧ ∀ S, IsUnion v B S → gW n (cnt (dI v n) n) T (dI (flipL v 1 S) n) = dI (flipL v 1 fun p => S p ^^ R p) n

/-- Every admissible partition is one of the labelings, whose generators are flips. -/
theorem gens_flip {n : ℕ} {v : List ℕ} (hr : RingVec n v) {B : ℕ → ℕ → Prop} (hA : Adm v 1 B) :
    ∃ l ∈ ncAux (mOf (cnt (dI v n) n)), ∀ T ∈ gensOf (mOf (cnt (dI v n) n)) l, Flips n v B T := by
  obtain ⟨hk, hv, hp, hp0⟩ := hr
  set i := dI v n with hi
  set j := cnt i n with hjdef
  set l := lamL B hA.equiv i n with hl
  set ks := runKeys (mOf j) l with hks
  have hM := two_mOf j
  refine ⟨l, mem_ncAux _ l (lamL_length hA.equiv i n) (minNC_lamL hk hA), fun T hT => ?_⟩
  have hj : 1 ≤ j := by
    by_contra h
    have h0 : mOf j = 0 := by unfold mOf; omega
    have : l = [] := List.eq_nil_of_length_eq_zero ((lamL_length hA.equiv i n).trans h0)
    rw [h0, this] at hT
    exact absurd hT (by decide +revert)
  unfold gensOf at hT
  have := List.mem_of_mem_dropLast hT
  simp only [List.mem_map] at this
  obtain ⟨K, _, rfl⟩ := this
  refine ⟨fun p => ks.getD (rho i n p) 0 == K, fun a b ha hb hab => ?_, fun S hS =>
    tog_flip hk hv hp hj ks K S fun q hq hx => hS _ _ (by omega) (by omega) (hA.edge q (by omega) hx)⟩
  have hM2 : 0 < 2 * mOf j := by omega
  have g1 : ks.getD (rho i n a) 0 = clsKey l (rho i n a) := get_map_range _ (Nat.mod_lt _ hM2)
  have g2 : ks.getD (rho i n b) 0 = clsKey l (rho i n b) := get_map_range _ (Nat.mod_lt _ hM2)
  show (ks.getD (rho i n a) 0 == K) = (ks.getD (rho i n b) 0 == K)
  rw [g1, g2]
  exact congrArg (· == K) (key_rel hk hv hp hp0 hA (show a ≤ n by omega) (show b ≤ n by omega) hab hj)

theorem dI_flip_lt {n : ℕ} {v : List ℕ} (hr : RingVec n v) (S : ℕ → Bool) : dI (flipL v 1 S) n < 3 ^ n := dI_lt' (get_flipL_lt4 hr.2.1 S)

theorem dI_flip_none {n : ℕ} {v : List ℕ} (hr : RingVec n v) : dI (flipL v 1 fun _ => false) n = dI v n := by
  apply eq_of_digits n _ _ (dI_flip_lt hr _) (dI_lt' (get_lt4 hr.2.1))
  intro q hq
  rw [flip_digit hr.1 hr.2.1 hr.2.2.1 _ (fun _ _ _ => rfl) hq]; simp

end FCT.Bulk

namespace FCT.Bulk

/-! ### Color permutations give relabeling closure -/

/-- Closed under permutations of the four colors. -/
def PermClosed (Λ : List ℕ → Prop) : Prop :=
  ∀ v, Λ v → ∀ σ : ℕ → ℕ, (∀ x < 4, σ x < 4) → (∀ x < 4, ∀ y < 4, σ x = σ y → x = y) → Λ (v.map σ)

theorem xor_aut : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ∀ x y : Fin 4, x ≠ y →
    ((if x.val = 0 then 0 else (if x.val = 1 then a.val else if x.val = 2 then b.val else c.val) + 1) ^^^
      (if y.val = 0 then 0 else (if y.val = 1 then a.val else if y.val = 2 then b.val else c.val) + 1)) - 1 =
    (if (x.val ^^^ y.val) - 1 = 0 then a.val else if (x.val ^^^ y.val) - 1 = 1 then b.val else c.val) := by
  decide

/-- A permutation of the digit codes comes from a permutation of the colors. -/
theorem rl_perm {n : ℕ} {π : ℕ → ℕ} (hπ : ∀ c < 3, π c < 3) (hinj : ∀ c < 3, ∀ c' < 3, π c = π c' → c = c') :
    ∃ A : ℕ → ℕ, (∀ x < 4, A x < 4) ∧ (∀ x < 4, ∀ y < 4, A x = A y → x = y) ∧ ∀ v, RingVec n v → dI (v.map A) n = rl n π (dI v n) := by
  set A : ℕ → ℕ := fun x => if x = 0 then 0 else π (x - 1) + 1 with hAdef
  have hA4 : ∀ x < 4, A x < 4 := by
    intro x hx; simp only [hAdef]; split_ifs
    · omega
    · have := hπ (x - 1) (by omega); omega
  have hAi : ∀ x < 4, ∀ y < 4, A x = A y → x = y := by
    intro x hx y hy e
    simp only [hAdef] at e
    split_ifs at e with h1 h2 h2 <;>
      first | omega | (have := hinj (x - 1) (by omega) (y - 1) (by omega) (by omega); omega)
  refine ⟨A, hA4, hAi, fun v ⟨hk, hv, hp, hp0⟩ => ?_⟩
  have hgm : ∀ t, t < n + 1 → Dred.get (v.map A) t = A (Dred.get v t) := by
    intro t ht
    unfold Dred.get
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by omega),
      List.getElem_map]
  have hg' : ∀ t, Dred.get (v.map A) t < 4 := by
    intro t
    by_cases ht : t < n + 1
    · rw [hgm t ht]; exact hA4 _ (get_lt4 hv t)
    · unfold Dred.get; rw [List.getD_eq_default _ _ (by simp; omega)]; norm_num
  apply eq_of_digits n _ _ (dI_lt' hg') (fromDigits_lt _ (fun q => hπ _ (digit_lt _ q)) n)
  intro q hq
  rw [digit_dI' hg' hq, hgm _ (by omega), hgm _ (by omega),
    digit_fromDigits _ (fun q => hπ _ (digit_lt _ q)) n q hq, digit_dI hv hp hq]
  have h0 := hp (q + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at h0
  have x4 := get_lt4 hv (q + 1)
  have y4 := get_lt4 hv q
  have hne : Dred.get v (q + 1) ≠ Dred.get v q := by
    intro e; rw [e, Nat.xor_self] at h0; exact h0 rfl
  have p0 := hπ 0 (by norm_num)
  have p1 := hπ 1 (by norm_num)
  have p2 := hπ 2 (by norm_num)
  have key := xor_aut ⟨π 0, p0⟩ ⟨π 1, p1⟩ ⟨π 2, p2⟩
    (fun h => by have := hinj 0 (by norm_num) 1 (by norm_num) (congrArg Fin.val h); omega)
    (fun h => by have := hinj 0 (by norm_num) 2 (by norm_num) (congrArg Fin.val h); omega)
    (fun h => by have := hinj 1 (by norm_num) 2 (by norm_num) (congrArg Fin.val h); omega)
    ⟨_, x4⟩ ⟨_, y4⟩ (fun h => hne (congrArg Fin.val h))
  simp only at key
  have hAx : ∀ x < 4, A x = (if x = 0 then 0 else
      (if x = 1 then π 0 else if x = 2 then π 1 else π 2) + 1) := by
    intro x hx
    simp only [hAdef]
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl | rfl | rfl | rfl <;> rfl
  have hπk : ∀ k < 3, π k = (if k = 0 then π 0 else if k = 1 then π 1 else π 2) := by
    intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> rfl
  rw [hAx _ x4, hAx _ y4, key, ← hπk _ (by have := xor_lt4 x4 y4; omega)]

theorem rclosed_of_perm {n : ℕ} {Λ : List ℕ → Prop} (hΛ : ∀ v, Λ v → RingVec n v)
    (hP : PermClosed Λ) : RClosed n (wordsOf n Λ) := by
  rintro _ ⟨v, hv, rfl⟩ π hπ hinj
  obtain ⟨A, h1, h2, h3⟩ := rl_perm (n := n) hπ hinj
  exact ⟨_, hP v hv A h1 h2, h3 v (hΛ v hv)⟩

end FCT.Bulk

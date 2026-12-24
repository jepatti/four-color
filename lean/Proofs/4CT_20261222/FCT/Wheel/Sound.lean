module

public import FCT.Wheel.Layer
public import FCT.LD.Pop

@[expose] public section

/-!
# Soundness of the letter-by-letter search

`search_sound` follows one word `c` through the search. The partial wheel of `c` after some letters has
the set `rem ∧ bad` and the count `cnt`; at every step some kept wheel is at least as good, so an empty
last layer means that the bound was reached on the way.
-/
namespace FCT.Wheel
open FCT.LD Finset

/-- the pattern `K` says something about the letter `u` -/
def tc (K u : ℕ) : Bool := (List.range 5).any (fun a => K.testBit (5 * u + a))

theorem tc_of {K u a : ℕ} (ha : a < 5) (h : K.testBit (5 * u + a) = true) : tc K u = true :=
  List.any_eq_true.mpr ⟨a, List.mem_range.mpr ha, h⟩

section word
variable (l : List ℕ) (np m : ℕ) (c : ℕ → ℕ)

def pt (i : ℕ) : ℕ := l.getD i 0

/-- letters still to be read matter for pattern `i` -/
def rem (us : List ℕ) (i : ℕ) : Bool := us.any (tc (pt l i))

open Classical in
/-- pattern `i` is excluded by a letter outside `us` -/
noncomputable def kil (us : List ℕ) (i : ℕ) : Bool := decide (∃ u, u ∉ us ∧ (pt l i).testBit (5 * u + c u) = true)

/-- bad for a counterexample: a receiving pattern that is excluded, another one that is not -/
noncomputable def bad (us : List ℕ) (i : ℕ) : Bool := if i < np then kil l c us i else !kil l c us i

noncomputable def cnt (us : List ℕ) : ℕ := ((range m).filter (fun i => (!rem l us i && bad l np c us i) = true)).card

def State (S : ℕ) (us : List ℕ) : Prop := ∀ i, S.testBit i = (decide (i < l.length) && rem l us i && bad l np c us i)

/-- the tables of the letters `us` -/
def TabsOK : List Tab → List ℕ → Prop
  | [], [] => True
  | v :: vs, u :: us => TabOK l.length np m v (fun a i => (pt l i).testBit (5 * u + a)) (fun i => tc (pt l i) u && !rem l us i) ∧ TabsOK vs us
  | _, _ => False

variable {l np m c}

theorem kil_iff {us : List ℕ} {i : ℕ} : kil l c us i = true ↔ ∃ u, u ∉ us ∧ (pt l i).testBit (5 * u + c u) = true := by
  classical
  unfold kil; simp only [decide_eq_true_eq]

theorem kil_cons {us : List ℕ} {u : ℕ} (hu : u ∉ us) (i : ℕ) :
    kil l c us i = (kil l c (u :: us) i || (pt l i).testBit (5 * u + c u)) := by
  rw [Bool.eq_iff_iff, Bool.or_eq_true, kil_iff, kil_iff]
  constructor
  · rintro ⟨v, hv, h⟩
    by_cases hvu : v = u
    · subst hvu; exact Or.inr h
    · exact Or.inl ⟨v, by simp [hvu, hv], h⟩
  · rintro (⟨v, hv, h⟩ | h)
    · exact ⟨v, fun h' => hv (List.mem_cons_of_mem _ h'), h⟩
    · exact ⟨u, hu, h⟩

theorem kil_settled (hc : ∀ u, c u < 5) {us : List ℕ} {i : ℕ} (h : rem l us i = false) : kil l c us i = kil l c [] i := by
  rw [Bool.eq_iff_iff, kil_iff, kil_iff]
  constructor
  · rintro ⟨u, _, h⟩; exact ⟨u, by simp, h⟩
  · rintro ⟨u, _, h'⟩
    refine ⟨u, fun hu => ?_, h'⟩
    have := List.any_eq_false.mp h u hu
    exact this (tc_of (hc u) h')

theorem kil_nil {i : ℕ} : kil l c [] i = false ↔ Fit c (pt l i) := by
  rw [← Bool.not_eq_true, kil_iff]
  unfold Fit
  simp

theorem kil_mono {us : List ℕ} {i : ℕ} (h : kil l c us i = true) : kil l c [] i = true := by
  rw [kil_iff] at h ⊢
  obtain ⟨u, _, h⟩ := h; exact ⟨u, by simp, h⟩

theorem pcS_mono {x y : ℕ} (h : x &&& y = x) : pcS x ≤ pcS y := by
  have := pcS_split y x; rw [Nat.and_comm, h] at this; omega

theorem pcS_card {x : ℕ} {p : ℕ → Bool} {N : ℕ} (h : ∀ i, x.testBit i = (decide (i < N) && p i)) :
    pcS x = ((range N).filter (fun i => p i = true)).card := by
  rw [pcS_eq_count N x (Nat.lt_pow_two_of_testBit _ (fun i hi => by rw [h]; simp; omega))]
  congr 1; ext i; simp only [mem_filter, mem_range, h]
  constructor
  · rintro ⟨h1, h2⟩; simp [h1] at h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; simp [h1, h2]

/-- the true partial wheel after one more letter -/
theorem state_step (hc : ∀ u, c u < 5) {S u : ℕ} {us : List ℕ} (hu : u ∉ us) (hS : State l np c S (u :: us))
    {k : ℕ × ℕ} (hk : ∀ i, k.1.testBit i = (decide (i < np) && (pt l i).testBit (5 * u + c u)) ∧
      k.2.testBit i = (decide (i < l.length) && !(decide (np ≤ i) && (pt l i).testBit (5 * u + c u)))) (hnp : np ≤ l.length) (i : ℕ) :
    ((S ||| k.1) &&& k.2).testBit i = (decide (i < l.length) && rem l (u :: us) i && bad l np c us i) := by
  rw [Nat.testBit_and, Nat.testBit_or, hS i, (hk i).1, (hk i).2]
  unfold bad
  rw [kil_cons hu i]
  have h : (pt l i).testBit (5 * u + c u) = true → rem l (u :: us) i = true := fun h => by
    unfold rem; rw [List.any_cons, tc_of (hc u) h, Bool.true_or]
  by_cases h1 : i < np
  · have h2 : i < l.length := by omega
    have h3 : ¬ np ≤ i := by omega
    simp only [h1, h2, h3, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.not_false, Bool.and_true, ite_true]
    cases h4 : (pt l i).testBit (5 * u + c u)
    · simp
    · simp [h h4]
  · have h3 : np ≤ i := by omega
    simp only [h1, h3, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false, ite_false]
    cases decide (i < l.length) <;> cases rem l (u :: us) i <;> cases kil l c (u :: us) i <;> cases (pt l i).testBit (5 * u + c u) <;> rfl

/-- **Soundness.** -/
theorem search_sound (hc : ∀ u, c u < 5) (hnp : np ≤ m) (hm : m ≤ l.length) {M K : ℕ} (hM : M ≤ 1024) (hK : m ≤ 248 * K)
    (hf : ∀ i, m ≤ i → i < l.length → ¬ Fit c (pt l i)) :
    ∀ (vs : List Tab) (us : List ℕ) (q : Q), TabsOK l np m vs us → us.Nodup → q.Small l.length →
      search l.length M K vs q = true → ∀ S, State l np c S us → q.Cov S (cnt l np m c us) →
      M ≤ ((range m).filter (fun i => bad l np c [] i = true)).card
  | [], [], q, _, _, _, h, S, _, ⟨S', d', hm', _⟩ => by
    cases q with
    | nil => exact hm'.elim
    | cons => simp [search] at h
  | v :: vs, u :: us, q, ⟨hv, hvs⟩, hnd, hq, h, S, hS, ⟨S', d', hmem, hsub, hd⟩ => by
    obtain ⟨hu, hnd'⟩ := List.nodup_cons.mp hnd
    have h' : search l.length M K vs (thin l.length (layer M K v q .nil)) = true := by
      cases q with
      | nil => exact hmem.elim
      | cons => exact h
    obtain ⟨k, hk, hkb⟩ := hv.ks (c u) (hc u)
    have hst := state_step hc hu hS hkb (hnp.trans hm)
    set S1 := (S ||| k.1) &&& k.2 with hS1
    set S1' := (S' ||| k.1) &&& k.2 with hS1'
    have hsub1 : S1' &&& S1 = S1' := by
      apply Nat.eq_of_testBit_eq; intro i
      have := congrArg (fun z => z.testBit i) hsub
      simp only [hS1, hS1', Nat.testBit_and, Nat.testBit_or] at this ⊢
      revert this
      cases S'.testBit i <;> cases S.testBit i <;> cases k.1.testBit i <;> cases k.2.testBit i <;> simp
    have hsubm : ∀ x, S1' &&& x &&& (S1 &&& x) = S1' &&& x := fun x => by
      rw [Nat.and_comm S1 x, ← Nat.and_assoc, Nat.and_assoc S1' x x, Nat.and_self, Nat.and_assoc, Nat.and_comm x S1,
        ← Nat.and_assoc, hsub1]
    have hlast : ∀ i, (tc (pt l i) u && !rem l us i) = true → rem l (u :: us) i = true ∧ rem l us i = false := fun i h => by
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
      exact ⟨by unfold rem; rw [List.any_cons, h.1, Bool.true_or], h.2⟩
    have hlast' : ∀ i, (tc (pt l i) u && !rem l us i) = (rem l (u :: us) i && !rem l us i) := fun i => by
      unfold rem; rw [List.any_cons]; cases tc (pt l i) u <;> cases us.any (tc (pt l i)) <;> rfl
    have hbK : ∀ x y : ℕ, (∀ i, y.testBit i = true → i < m) → x &&& y < 2 ^ (248 * K) := fun x y hy =>
      Nat.and_lt_two_pow _ (Nat.lt_pow_two_of_testBit _ (fun i hi => by
        cases hb : y.testBit i
        · rfl
        · have := hy i hb; omega))
    have hplm : ∀ i, v.pl.testBit i = true → i < m := fun i h => by
      rw [hv.pl, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h; omega
    have hlpm : ∀ i, v.lp.testBit i = true → i < m := fun i h => by
      rw [hv.lp, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    have hlp : ∀ x, pop K (x &&& v.lp) ≤ pop K (x &&& v.pl) := fun x => by
      rw [pop_eq (hbK _ _ hlpm), pop_eq (hbK _ _ hplm)]
      apply pcS_mono
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and, hv.lp, hv.pl]
      cases x.testBit i <;> cases decide (i < m) <;> cases decide (i < np) <;> cases (tc (pt l i) u && !rem l us i) <;> rfl
    rcases layer_mem (M := M) (K := K) hk q .nil hmem with hx | hx | hx
    · -- a forbidden pattern would fit
      exfalso
      obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hx
      have h1 := congrArg (fun z => z.testBit i) (hsubm v.lc)
      simp only [← hS1'] at hi
      simp only [Nat.testBit_and] at h1 hi
      rw [hi, Bool.true_and, hst i, hv.lc] at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨h2, _⟩, h3⟩, ⟨h4, _⟩, h5⟩ := h1
      have h6 := (hlast i (by simpa using h5)).2
      refine hf i h4 h2 (kil_nil.mp ?_)
      rw [← kil_settled hc h6]
      unfold bad at h3
      rw [ite_eq_right (by omega)] at h3
      simpa using h3
    · -- the bound is reached
      have h1 : pop K (S1' &&& v.pl) ≤ pcS (S1 &&& v.pl) := by
        rw [pop_eq (hbK _ _ hplm)]; exact pcS_mono (hsubm _)
      have h2 : pcS (S1 &&& v.pl) = ((range m).filter (fun i => (rem l (u :: us) i && bad l np c us i &&
          (decide (i < np) || !rem l us i)) = true)).card := by
        apply pcS_card; intro i
        rw [Nat.testBit_and, hst i, hv.pl, hlast']
        by_cases hi : i < m
        · have : i < l.length := by omega
          simp only [hi, this, decide_true, Bool.true_and]
          cases rem l (u :: us) i <;> cases bad l np c us i <;> cases decide (i < np) <;> cases rem l us i <;> rfl
        · have : ¬ i < np := by omega
          simp [hi, this]
      have h3 : cnt l np m c (u :: us) + pcS (S1 &&& v.pl) ≤ ((range m).filter (fun i => bad l np c [] i = true)).card := by
        rw [h2, cnt, ← card_union_of_disjoint (by
          rw [disjoint_left]; intro i h1 h2
          simp only [mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
          rw [h1.2.1] at h2; simp at h2)]
        apply card_le_card
        intro i hi
        simp only [mem_union, mem_filter, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, decide_eq_true_eq] at hi ⊢
        rcases hi with ⟨h0, h1, h2⟩ | ⟨h0, ⟨_, h2⟩, h3⟩
        · refine ⟨h0, ?_⟩; unfold bad at h2 ⊢; rw [← kil_settled hc h1]; exact h2
        · refine ⟨h0, ?_⟩
          rcases h3 with h3 | h3
          · unfold bad at h2 ⊢; rw [ite_eq_left h3] at h2 ⊢; exact kil_mono h2
          · unfold bad at h2 ⊢; rw [← kil_settled hc h3]; exact h2
      have hx' : M ≤ d' + pop K (S1' &&& v.pl) := hx
      omega
    · -- the successor is kept
      have hnl : v.nl < 2 ^ l.length := Nat.lt_pow_two_of_testBit _ (fun i hi => by rw [hv.nl]; simp; omega)
      have hsm := layer_small (v := v) hM hnl hlp q .nil (fun _ _ h => h.elim)
      obtain ⟨t1, t2⟩ := thin_spec hsm
      refine search_sound hc hnp hm hM hK hf vs us _ hvs hnd' t1 h' (S1 &&& v.nl) ?_ (t2 _ _ ⟨_, _, hx, hsubm _, ?_⟩)
      · intro i
        rw [Nat.testBit_and, hst i, hv.nl, hlast']
        have : rem l us i = true → rem l (u :: us) i = true := fun h => by unfold rem at h ⊢; rw [List.any_cons, h, Bool.or_true]
        revert this
        cases decide (i < l.length) <;> cases rem l (u :: us) i <;> cases bad l np c us i <;> cases rem l us i <;> simp
      · have h1 : pop K (S1' &&& v.lp) ≤ pcS (S1 &&& v.lp) := by
          rw [pop_eq (hbK _ _ hlpm)]; exact pcS_mono (hsubm _)
        have h2 : pcS (S1 &&& v.lp) = ((range m).filter (fun i => (rem l (u :: us) i && bad l np c us i && !rem l us i) = true)).card := by
          apply pcS_card; intro i
          rw [Nat.testBit_and, hst i, hv.lp, hlast']
          by_cases hi : i < m
          · have : i < l.length := by omega
            simp only [hi, this, decide_true, Bool.true_and]
            cases rem l (u :: us) i <;> cases bad l np c us i <;> cases rem l us i <;> rfl
          · simp [hi]
        have h3 : cnt l np m c us = cnt l np m c (u :: us) + pcS (S1 &&& v.lp) := by
          rw [h2, cnt, cnt, ← card_union_of_disjoint (by
            rw [disjoint_left]; intro i h1 h2
            simp only [mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
            rw [h1.2.1] at h2; simp at h2)]
          congr 1; ext i
          simp only [mem_union, mem_filter, Bool.and_eq_true, Bool.not_eq_true']
          have hr : rem l (u :: us) i = false → rem l us i = false := fun h => by
            unfold rem at h ⊢; rw [List.any_cons, Bool.or_eq_false_iff] at h; exact h.2
          have hb : rem l (u :: us) i = false → bad l np c us i = bad l np c (u :: us) i := fun h => by
            unfold bad; rw [kil_settled hc h, kil_settled hc (hr h)]
          constructor
          · rintro ⟨h0, h1, h2⟩
            cases h3 : rem l (u :: us) i
            · exact Or.inl ⟨h0, rfl, by rw [← hb h3]; exact h2⟩
            · exact Or.inr ⟨h0, ⟨rfl, h2⟩, h1⟩
          · rintro (⟨h0, h1, h2⟩ | ⟨h0, ⟨_, h2⟩, h1⟩)
            · exact ⟨h0, hr h1, by rw [hb h1]; exact h2⟩
            · exact ⟨h0, h1, h2⟩
        show d' + pop K (S1' &&& v.lp) ≤ _
        omega
  | [], _ :: _, _, h, _, _, _, _, _, _ => h.elim
  | _ :: _, [], _, h, _, _, _, _, _, _ => h.elim
end word
end FCT.Wheel

module

public import FCT.Wheel.Sound
public import FCT.LD.Build

@[expose] public section

/-!
# From a list of patterns to the tables

`count P G C` decides that no word avoiding the forbidden patterns `C` fits more than `T` receiving
patterns beyond the sending ones. It splits off patterns that say nothing, keeps the forbidden patterns on
letters that matter, transposes the bit matrix and runs the search.
-/
namespace FCT.Wheel
open FCT.LD Finset

/-! ### small loops with explicit recursors -/

noncomputable def len (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ r => Nat.succ r) l
noncomputable def zeros (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun K _ r => Bool.rec (motive := fun _ => ℕ) r (Nat.succ r) (Nat.beq K 0)) l
/-- the elements passing `f` -/
noncomputable def sel (f : ℕ → Bool) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun K _ r => Bool.rec (motive := fun _ => List ℕ) r (K :: r) (f K)) l
noncomputable def union (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun K _ r => Nat.lor K r) l
/-- the bits of the letters `us` -/
noncomputable def fill (us : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun u _ r => Nat.lor (Nat.shiftLeft 31 (Nat.mul 5 u)) r) us

theorem len_eq : ∀ l : List ℕ, len l = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_eq l)
theorem sel_eq (f : ℕ → Bool) : ∀ l : List ℕ, sel f l = l.filter f
  | [] => rfl
  | K :: l => by
    show Bool.rec (motive := fun _ => List ℕ) (sel f l) (K :: sel f l) (f K) = _
    rw [List.filter_cons, sel_eq f l]; cases f K <;> rfl
theorem zeros_eq : ∀ l : List ℕ, zeros l = l.countP (fun K => Nat.beq K 0)
  | [] => rfl
  | K :: l => by
    show Bool.rec (motive := fun _ => ℕ) (zeros l) (Nat.succ (zeros l)) (Nat.beq K 0) = _
    rw [List.countP_cons, zeros_eq l]; cases Nat.beq K 0 <;> simp
theorem union_testBit (t : ℕ) : ∀ l : List ℕ, (union l).testBit t = l.any (fun K => K.testBit t)
  | [] => by simp [union]
  | K :: l => by
    show (K ||| union l).testBit t = _
    rw [Nat.testBit_or, union_testBit t l, List.any_cons]
theorem fill_testBit {u a : ℕ} (ha : a < 5) : ∀ us : List ℕ, (fill us).testBit (5 * u + a) = decide (u ∈ us)
  | [] => by simp [fill]
  | v :: us => by
    show ((31 <<< (5 * v)) ||| fill us).testBit _ = _
    rw [Nat.testBit_or, fill_testBit ha us, Nat.testBit_shiftLeft, show (31 : ℕ) = 2 ^ 5 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · left; omega
      · exact Or.inr h
    · rintro (rfl | h)
      · left; omega
      · exact Or.inr h

/-! ### tables -/

noncomputable def tabs (np m W : ℕ) (B : List ℕ) (us : List ℕ) : List Tab × ℕ :=
  List.rec (motive := fun _ => List Tab × ℕ) ([], 0)
    (fun u _ r => (fun s => (fun a b c d e => (fun t => (fun last =>
        (⟨List.rec (motive := fun _ => List (ℕ × ℕ)) []
            (fun k _ r => (Nat.land k (ones np), Nat.xor (ones W) (Nat.land k (Nat.xor (ones W) (ones np)))) :: r)
            (dedupN (a :: b :: c :: d :: e :: [])),
          Nat.land last (Nat.xor (ones W) (ones m)), Nat.lor (ones np) (Nat.land last (ones m)), Nat.land last (ones m),
          Nat.xor (ones W) last⟩ :: r.1, Nat.lor t r.2))
        (Nat.xor t (Nat.land t r.2)))
        (Nat.lor a (Nat.lor b (Nat.lor c (Nat.lor d e)))))
      (row B s) (row B (Nat.add s 1)) (row B (Nat.add s 2)) (row B (Nat.add s 3)) (row B (Nat.add s 4)))
      (Nat.mul 5 u)) us

theorem pt_out {l : List ℕ} {i : ℕ} (h : l.length ≤ i) : pt l i = 0 := by
  unfold pt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

theorem ks_mem (f : ℕ → ℕ × ℕ) : ∀ (l : List ℕ) {k : ℕ}, k ∈ l →
    f k ∈ List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun k _ r => f k :: r) l
  | k' :: l, k, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ks_mem f l h)

theorem tabs_ok {l : List ℕ} {np m : ℕ} (hnp : np ≤ m) (hm : m ≤ l.length) (hl : ∀ K ∈ l, K < 2 ^ 256) {f : ℕ} (hf : l.length ≤ 256 * f) :
    ∀ us : List ℕ, (∀ u ∈ us, u < 51) → TabsOK l np m (tabs np m l.length (blocks f l) us).1 us ∧
      ∀ i, (tabs np m l.length (blocks f l) us).2.testBit i = rem l us i
  | [], _ => ⟨trivial, fun i => by simp [tabs, rem]⟩
  | u :: us, hu => by
    obtain ⟨h1, h2⟩ := tabs_ok hnp hm hl hf us (fun v hv => hu v (List.mem_cons_of_mem _ hv))
    have hu' := hu u (List.mem_cons_self ..)
    have hr : ∀ a < 5, ∀ i, (row (blocks f l) (5 * u + a)).testBit i = (pt l i).testBit (5 * u + a) :=
      fun a ha i => row_testBit (by omega) f l hf hl i
    set B := blocks f l with hB
    set t := row B (5 * u) ||| (row B (5 * u + 1) ||| (row B (5 * u + 2) ||| (row B (5 * u + 3) ||| row B (5 * u + 4)))) with ht
    have ht' : ∀ i, t.testBit i = tc (pt l i) u := fun i => by
      simp only [ht, Nat.testBit_or, hr 1 (by norm_num), hr 2 (by norm_num), hr 3 (by norm_num), hr 4 (by norm_num)]
      rw [show (row B (5 * u)).testBit i = _ from hr 0 (by norm_num) i]
      simp [tc, List.range_succ]
    set r2 := (tabs np m l.length B us).2 with hr2
    set last := t ^^^ (t &&& r2) with hlast
    have hla : ∀ i, last.testBit i = (tc (pt l i) u && !rem l us i) := fun i => by
      simp only [hlast, Nat.testBit_xor, Nat.testBit_and, ht', h2]
      cases tc (pt l i) u <;> cases rem l us i <;> rfl
    have hltW : ∀ i, tc (pt l i) u = true → i < l.length := fun i h => by
      by_contra hc
      rw [pt_out (by omega)] at h; simp [tc] at h
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, h1⟩, fun i => ?_⟩
    · intro a ha
      refine ⟨_, ks_mem (fun k => (Nat.land k (ones np), Nat.xor (ones l.length) (Nat.land k (Nat.xor (ones l.length) (ones np)))))
        (dedupN [row B (5 * u), row B (5 * u + 1), row B (5 * u + 2), row B (5 * u + 3), row B (5 * u + 4)])
        (k := row B (5 * u + a)) (mem_dedupN _ _ (by interval_cases a <;> simp)), fun i => ⟨?_, ?_⟩⟩
      · show (row B (5 * u + a) &&& ones np).testBit i = _
        rw [Nat.testBit_and, hr a ha, ones_testBit, Bool.and_comm]
      · show (ones l.length ^^^ (row B (5 * u + a) &&& (ones l.length ^^^ ones np))).testBit i = _
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, hr a ha, ones_testBit, ones_testBit]
        by_cases hi : i < l.length
        · by_cases h3 : i < np
          · have : ¬ np ≤ i := by omega
            simp [hi, h3, this]
          · have : np ≤ i := by omega
            simp [hi, h3, this]
        · have h3 : ¬ i < np := by omega
          simp [hi, h3]
    · intro i
      show (last &&& (ones l.length ^^^ ones m)).testBit i = _
      rw [Nat.testBit_and, hla, Nat.testBit_xor, ones_testBit, ones_testBit]
      by_cases hi : i < l.length <;> by_cases h3 : i < m
      · have : ¬ m ≤ i := by omega
        simp [hi, h3, this]
      · have : m ≤ i := by omega
        simp [hi, h3, this]
      · omega
      · simp [hi, h3]
    · intro i
      show (ones np ||| (last &&& ones m)).testBit i = _
      rw [Nat.testBit_or, Nat.testBit_and, hla, ones_testBit, ones_testBit, Bool.and_comm (decide (i < m))]
    · intro i
      show (last &&& ones m).testBit i = _
      rw [Nat.testBit_and, hla, ones_testBit, Bool.and_comm (decide (i < m))]
    · intro i
      show (ones l.length ^^^ last).testBit i = _
      rw [Nat.testBit_xor, hla, ones_testBit]
      by_cases hi : i < l.length
      · simp [hi]
      · have : tc (pt l i) u = false := by
          cases h : tc (pt l i) u
          · rfl
          · exact absurd (hltW i h) hi
        simp [hi, this]
    · show (t ||| r2).testBit i = _
      rw [Nat.testBit_or, ht', h2]; unfold rem; rw [List.any_cons]

/-! ### counting -/

open Classical in
/-- how many patterns the word fits -/
noncomputable def fits (c : ℕ → ℕ) (l : List ℕ) : ℕ := l.countP (fun K => decide (Fit c K))

theorem fits_nil (c : ℕ → ℕ) : fits c [] = 0 := rfl
open Classical in
theorem fits_cons (c : ℕ → ℕ) (K : ℕ) (l : List ℕ) : fits c (K :: l) = fits c l + if Fit c K then 1 else 0 := by
  unfold fits; rw [List.countP_cons]; simp
theorem fits_append (c : ℕ → ℕ) (a b : List ℕ) : fits c (a ++ b) = fits c a + fits c b := List.countP_append

theorem fit_zero (c : ℕ → ℕ) : Fit c 0 := fun _ => Nat.zero_testBit _

theorem fits_split (c : ℕ → ℕ) : ∀ l : List ℕ, fits c l = zeros l + fits c (sel (fun K => !Nat.beq K 0) l)
  | [] => rfl
  | K :: l => by
    have ih := fits_split c l
    rw [zeros_eq, sel_eq] at ih ⊢
    rw [fits_cons, List.countP_cons, List.filter_cons, ih]
    cases h : Nat.beq K 0
    · simp [fits_cons, Nat.add_assoc]
    · have : K = 0 := Nat.eq_of_beq_eq_true h
      subst this; simp [fit_zero]; omega

theorem sum_getD (f : ℕ → ℕ) : ∀ l : List ℕ, ∑ i ∈ range l.length, f (l.getD i 0) = (l.map f).sum
  | [] => rfl
  | K :: l => by rw [List.length_cons, sum_range_succ', List.map_cons, List.sum_cons, ← sum_getD f l]; simp [Nat.add_comm]

theorem bad_card (c : ℕ → ℕ) (p g r : List ℕ) :
    ((range (p.length + g.length)).filter (fun i => bad (p ++ (g ++ r)) p.length c [] i = true)).card + fits c p = p.length + fits c g := by
  classical
  have h1 : ∀ i ∈ range p.length, (if bad (p ++ (g ++ r)) p.length c [] i = true then 1 else 0) = (fun K => if Fit c K then 0 else 1) (p.getD i 0) := by
    intro i hi
    have hi := mem_range.mp hi
    have e : pt (p ++ (g ++ r)) i = p.getD i 0 := by
      unfold pt; rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getD_eq_getElem?_getD]
    unfold bad; rw [ite_eq_left hi, ← e]
    cases h : kil (p ++ (g ++ r)) c [] i
    · simp [kil_nil.mp h]
    · have : ¬ Fit c (pt (p ++ (g ++ r)) i) := fun h' => by rw [kil_nil.mpr h'] at h; simp at h
      simp [this]
  have h2 : ∀ i ∈ range g.length, (if bad (p ++ (g ++ r)) p.length c [] (p.length + i) = true then 1 else 0) =
      (fun K => if Fit c K then 1 else 0) (g.getD i 0) := by
    intro i hi
    have hi := mem_range.mp hi
    have e : pt (p ++ (g ++ r)) (p.length + i) = g.getD i 0 := by
      unfold pt
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hi,
        List.getD_eq_getElem?_getD]
    unfold bad; rw [ite_eq_right (show ¬ p.length + i < p.length by omega), ← e]
    cases h : kil (p ++ (g ++ r)) c [] (p.length + i)
    · simp [kil_nil.mp h]
    · have : ¬ Fit c (pt (p ++ (g ++ r)) (p.length + i)) := fun h' => by rw [kil_nil.mpr h'] at h; simp at h
      simp [this]
  rw [card_filter, sum_range_add, sum_congr rfl h1, sum_congr rfl h2, sum_getD (fun K => if Fit c K then 0 else 1) p,
    sum_getD (fun K => if Fit c K then 1 else 0) g]
  have k1 : ∀ p : List ℕ, (p.map (fun K => if Fit c K then 0 else 1)).sum + fits c p = p.length := by
    intro p; induction p with
    | nil => rfl
    | cons K p ih => rw [List.map_cons, List.sum_cons, fits_cons, List.length_cons]; split_ifs <;> omega
  have k2 : ∀ g : List ℕ, (g.map (fun K => if Fit c K then 1 else 0)).sum = fits c g := by
    intro g; induction g with
    | nil => rfl
    | cons K g ih => rw [List.map_cons, List.sum_cons, fits_cons, ih]; omega
  have := k1 p; have := k2 g; omega

/-! ### the check -/

/-- `us` lists the letters `0 … N-1` once each, in the order in which the search reads them -/
def Layout (N : ℕ) (us : List ℕ) : Bool :=
  (List.range N).all (fun u => us.contains u) && us.all (fun u => Nat.blt u N) && decide us.Nodup && Nat.ble N 51

/-- `p`, `g`: receiving and sending patterns with something to exclude; `us`: the letters they mention -/
noncomputable def ring (us : List ℕ) (M np m W : ℕ) (l : List ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) false
    (search W M (Nat.succ (Nat.div m 248)) (tabs np m W (blocks (Nat.succ (Nat.div W 256)) l) us).1
      (.cons (Nat.xor (ones W) (ones np)) 0 .nil)) (Nat.ble M 1024)) true (Nat.beq M 0)

noncomputable def count (us : List ℕ) (T : ℕ) (P G C : List ℕ) : Bool :=
  (fun p g => (fun us' np => (fun cs m =>
      ring us' (Nat.sub (Nat.add (zeros P) np) (Nat.add (zeros G) T)) np m (Nat.add m (len cs)) (p ++ (g ++ cs)))
      (sel (fun K => Nat.beq (Nat.land K (fill us')) K) C) (Nat.add np (len g)))
      (sel (fun u => !Nat.beq (Nat.land (Nat.shiftRight (Nat.lor (union p) (union g)) (Nat.mul 5 u)) 31) 0) us) (len p))
    (sel (fun K => !Nat.beq K 0) P) (sel (fun K => !Nat.beq K 0) G)

theorem count_ok {N : ℕ} {us : List ℕ} (hU : Layout N us = true) {T : ℕ} {P G C : List ℕ}
    (hb : ∀ K ∈ P ++ (G ++ C), K < 2 ^ (5 * N)) (h : count us T P G C = true) {c : ℕ → ℕ} (hc : ∀ u, c u < 5)
    (hC : ∀ K ∈ C, ¬ Fit c K) : fits c P ≤ fits c G + T := by
  simp only [Layout, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.contains_iff_mem, Nat.blt_eq,
    decide_eq_true_eq, Nat.ble_eq] at hU
  obtain ⟨⟨⟨hU1, hU2⟩, hU3⟩, hN⟩ := hU
  set p := sel (fun K => !Nat.beq K 0) P with hp
  set g := sel (fun K => !Nat.beq K 0) G with hg
  set us' := sel (fun u => !Nat.beq (Nat.land (Nat.shiftRight (Nat.lor (union p) (union g)) (Nat.mul 5 u)) 31) 0) us with hus'
  set cs := sel (fun K => Nat.beq (Nat.land K (fill us')) K) C with hcs
  set l := p ++ (g ++ cs) with hl
  have h' : ring us' (zeros P + p.length - (zeros G + T)) p.length (p.length + g.length) l.length l = true := by
    have e : l.length = p.length + g.length + cs.length := by simp [hl, Nat.add_assoc]
    rw [e, ← len_eq p, ← len_eq g, ← len_eq cs]; exact h
  have hsub : ∀ u ∈ us', u ∈ us := fun u hu => by rw [hus', sel_eq] at hu; exact (List.mem_filter.mp hu).1
  have hpg : ∀ K ∈ p ++ g, K ∈ P ++ (G ++ C) ∧ K ≠ 0 := by
    intro K hK
    rcases List.mem_append.mp hK with h | h
    · rw [hp, sel_eq] at h; have := List.mem_filter.mp h
      exact ⟨List.mem_append_left _ this.1, fun h0 => by have := this.2; rw [h0] at this; exact absurd this (by decide)⟩
    · rw [hg, sel_eq] at h; have := List.mem_filter.mp h
      exact ⟨List.mem_append_right _ (List.mem_append_left _ this.1), fun h0 => by have := this.2; rw [h0] at this; exact absurd this (by decide)⟩
  have hcsC : ∀ K ∈ cs, K ∈ C ∧ K &&& fill us' = K := by
    intro K hK; rw [hcs, sel_eq] at hK
    have := List.mem_filter.mp hK; exact ⟨this.1, Nat.eq_of_beq_eq_true this.2⟩
  -- every bit of a listed pattern belongs to a listed letter
  have hbit : ∀ K ∈ l, ∀ u a, a < 5 → K.testBit (5 * u + a) = true → u ∈ us' := by
    intro K hK u a ha h
    have hcase : K ∈ p ++ g ∨ K ∈ cs := by
      rw [hl] at hK
      rcases List.mem_append.mp hK with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · rcases List.mem_append.mp h with h | h
        · exact Or.inl (List.mem_append_right _ h)
        · exact Or.inr h
    rcases hcase with hK | hK
    · obtain ⟨h1, _⟩ := hpg K hK
      have huN : u < N := by
        by_contra hc'
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hb K h1) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at h
        simp at h
      rw [hus', sel_eq, List.mem_filter]
      refine ⟨hU1 u huN, ?_⟩
      simp only [Bool.not_eq_true']
      by_contra hz
      have hz' : Nat.land (Nat.shiftRight (Nat.lor (union p) (union g)) (Nat.mul 5 u)) 31 = 0 := by simpa using hz
      have ht : (((union p ||| union g) >>> (5 * u)) &&& (2 ^ 5 - 1)).testBit a = true := by
        rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, union_testBit, union_testBit, Nat.testBit_two_pow_sub_one,
          ← List.any_append]
        simp only [ha, decide_true, Bool.and_true]
        exact List.any_eq_true.mpr ⟨K, hK, h⟩
      have : ((union p ||| union g) >>> (5 * u)) &&& (2 ^ 5 - 1) = 0 := hz'
      rw [this, Nat.zero_testBit] at ht; simp at ht
    · obtain ⟨_, h1⟩ := hcsC K hK
      rw [← h1, Nat.testBit_and, fill_testBit ha, Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2
  have h256 : ∀ K ∈ l, K < 2 ^ 256 := by
    intro K hK
    apply Nat.lt_pow_two_of_testBit
    intro t ht
    cases h1 : K.testBit t
    · rfl
    · have e : t = 5 * (t / 5) + t % 5 := by omega
      rw [e] at h1
      have := hU2 _ (hsub _ (hbit K hK _ _ (Nat.mod_lt _ (by norm_num)) h1)); omega
  have hun : us'.Nodup := by rw [hus', sel_eq]; exact hU3.filter _
  have hmem : ∀ i, i < l.length → pt l i ∈ l := fun i hi => by
    unfold pt; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have hW : p.length + g.length ≤ l.length := by simp [hl]
  obtain ⟨htab, _⟩ := tabs_ok (l := l) (np := p.length) (m := p.length + g.length) (by omega) hW h256
    (f := Nat.succ (Nat.div l.length 256)) (by show l.length ≤ 256 * (l.length / 256 + 1); omega) us'
    (fun u hu => by have := hU2 u (hsub u hu); omega)
  have hb' : ∀ b x : Bool, Bool.rec (motive := fun _ => Bool) false x b = true → b = true ∧ x = true := by
    intro b x; cases b <;> simp
  have s1 := fits_split c P
  have s2 := fits_split c G
  rw [← hp] at s1; rw [← hg] at s2
  by_cases hM : zeros P + p.length - (zeros G + T) = 0
  · have : fits c p ≤ p.length := List.countP_le_length
    omega
  have hM' : Nat.beq (zeros P + p.length - (zeros G + T)) 0 = false := by
    rw [← Bool.not_eq_true]; exact fun h => hM (Nat.eq_of_beq_eq_true h)
  unfold ring at h'
  rw [hM'] at h'
  obtain ⟨h1, h2⟩ := hb' _ _ h'
  have hkil : ∀ i, kil l c us' i = false := by
    intro i
    rw [← Bool.not_eq_true, kil_iff]
    rintro ⟨u, hu, h⟩
    by_cases hi : i < l.length
    · exact hu (hbit _ (hmem i hi) u _ (hc u) h)
    · rw [pt_out (by omega)] at h; simp at h
  have hrem : ∀ i, i < l.length → pt l i ≠ 0 → rem l us' i = true := by
    intro i hi h0
    obtain ⟨t, ht⟩ := Nat.exists_testBit_of_ne_zero h0
    have e : t = 5 * (t / 5) + t % 5 := by omega
    rw [e] at ht
    have h5 := Nat.mod_lt t (show 0 < 5 by norm_num)
    exact List.any_eq_true.mpr ⟨_, hbit _ (hmem i hi) _ _ h5 ht, tc_of h5 ht⟩
  have hne : ∀ i, i < l.length → ¬ Fit c (pt l i) ∨ i < p.length + g.length := by
    intro i hi
    by_cases h : i < p.length + g.length
    · exact Or.inr h
    · left
      have : pt l i ∈ cs := by
        unfold pt
        rw [hl, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
        have h3 : i - p.length - g.length < cs.length := by simp [hl] at hi; omega
        rw [List.getElem?_eq_getElem h3]; exact List.getElem_mem h3
      exact hC _ (hcsC _ this).1
  have h0 : ∀ i, i < l.length → pt l i ≠ 0 := by
    intro i hi hz
    rcases hne i hi with h | h
    · rw [hz] at h; exact h (fit_zero c)
    · have : pt l i ∈ p ++ g := by
        unfold pt
        rw [hl, ← List.append_assoc, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h),
          List.getElem?_eq_getElem (by simpa using h)]
        exact List.getElem_mem _
      exact (hpg _ this).2 hz
  have hfin := search_sound (l := l) (np := p.length) (m := p.length + g.length) hc (by omega) hW (Nat.ble_eq.mp h1)
    (K := Nat.succ (Nat.div (p.length + g.length) 248))
    (by show p.length + g.length ≤ 248 * ((p.length + g.length) / 248 + 1); omega)
    (fun i h3 h4 => (hne i h4).resolve_right (by omega)) _ us' _ htab hun
    (by
      rintro S d (⟨rfl, rfl⟩ | h)
      · refine ⟨Nat.xor_lt_two_pow ?_ (lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by norm_num) (show p.length ≤ l.length by omega))), by norm_num⟩ <;>
        · unfold ones; exact Nat.sub_lt (by positivity) (by norm_num)
      · exact h.elim) h2 (Nat.xor (ones l.length) (ones p.length))
    (by
      intro i
      show (ones l.length ^^^ ones p.length).testBit i = _
      rw [Nat.testBit_xor, ones_testBit, ones_testBit]
      unfold bad; rw [hkil i]
      by_cases hi : i < l.length
      · rw [hrem i hi (h0 i hi)]
        by_cases h3 : i < p.length <;> simp [hi, h3]
      · have h3 : ¬ i < p.length := by omega
        simp [hi, h3])
    ⟨_, _, Or.inl ⟨rfl, rfl⟩, Nat.and_self _, Nat.zero_le _⟩
  have hbc := bad_card c p g cs
  rw [← hl] at hbc
  omega
end FCT.Wheel

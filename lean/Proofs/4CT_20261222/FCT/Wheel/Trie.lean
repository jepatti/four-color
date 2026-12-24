module

public import FCT.Wheel.Rotate

@[expose] public section

/-!
# Patterns stored as trees

The walk fixes the spokes one by one. Most patterns agree on their first spokes, so a list of patterns is
stored as a tree branching on what it says about spoke after spoke; the rest of each pattern sits at the bottom.
`step b F` moves to the subtrees that allow the class with bit `b`.
-/
namespace FCT.Wheel
open FCT.LD

/-- a list of branches `m`, each with the tree below it; `one` is a pattern with nothing left to exclude -/
inductive Tr where
  | nil
  | one
  | cons (m : ℕ) (sub rest : Tr)

noncomputable def step (b : ℕ) (F : List Tr) : List Tr :=
  List.rec (motive := fun _ => List Tr) []
    (fun t _ r => Tr.rec (motive := fun _ => List Tr) r r
      (fun m s _ _ ih => Bool.rec (motive := fun _ => List Tr) ih (s :: ih) (Nat.beq (Nat.land m b) 0)) t) F

noncomputable def ones? (F : List Tr) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun t _ r => Tr.rec (motive := fun _ => Bool) r true (fun _ _ _ _ _ => r) t) F

noncomputable def codes (F : List Tr) : List ℕ :=
  List.rec (motive := fun _ => List ℕ) [] (fun t _ r => Tr.rec (motive := fun _ => List ℕ) r r (fun K _ _ _ ih => K :: ih) t) F

def shift (c : ℕ → ℕ) (m : ℕ) : ℕ → ℕ := fun u => c (m + u)

theorem fit_shift (c : ℕ → ℕ) (K : ℕ) : Fit c K ↔ K.testBit (c 0) = false ∧ Fit (shift c 1) (Nat.shiftRight K 5) := by
  have e : ∀ u, (Nat.shiftRight K 5).testBit (5 * u + c (1 + u)) = K.testBit (5 * (1 + u) + c (1 + u)) := fun u => by
    rw [show Nat.shiftRight K 5 = K >>> 5 from rfl, Nat.testBit_shiftRight]; congr 1; ring
  constructor
  · intro h; exact ⟨by simpa using h 0, fun u => by show (Nat.shiftRight K 5).testBit (5 * u + c (1 + u)) = false; rw [e]; exact h _⟩
  · rintro ⟨h0, h⟩ u
    rcases u with _ | u
    · simpa using h0
    · have : (Nat.shiftRight K 5).testBit (5 * u + c (1 + u)) = false := h u
      rw [e, Nat.add_comm 1 u] at this; exact this

theorem shift_succ (c : ℕ → ℕ) (m : ℕ) : shift (shift c m) 1 = shift c (m + 1) := by
  funext u; unfold shift; congr 1; ring

theorem and_bit {K a : ℕ} : K &&& 2 ^ a = 0 ↔ K.testBit a = false := by
  rw [Nat.and_two_pow]; cases K.testBit a <;> simp

theorem beq_bit (K a : ℕ) : Nat.beq (Nat.land K (2 ^ a)) 0 = !K.testBit a := by
  have := @and_bit K a
  cases h : K.testBit a
  · exact Nat.beq_eq.mpr (this.mpr h)
  · rw [Bool.not_true, ← Bool.not_eq_true, Nat.beq_eq]; intro h'; rw [this.mp h'] at h; simp at h

/-! ### counting what fits -/

open Classical in
/-- how many patterns of the tree the word fits; `k` letters are still to be branched on -/
noncomputable def Tr.cnt : Tr → ℕ → (ℕ → ℕ) → ℕ
  | .nil, _, _ => 0
  | .one, _, _ => 0
  | .cons m _ t, 0, c => t.cnt 0 c + if Fit c m then 1 else 0
  | .cons m s t, k + 1, c => t.cnt (k + 1) c + if m.testBit (c 0) = false then s.cnt k (shift c 1) else 0

noncomputable def cntF (F : List Tr) (k : ℕ) (c : ℕ → ℕ) : ℕ := (F.map (fun t => t.cnt k c)).sum

theorem cntF_cons (t : Tr) (F : List Tr) (k : ℕ) (c : ℕ → ℕ) : cntF (t :: F) k c = t.cnt k c + cntF F k c := by
  unfold cntF; rw [List.map_cons, List.sum_cons]

theorem cnt_step (c : ℕ → ℕ) (k : ℕ) : ∀ F : List Tr, cntF (step (2 ^ c 0) F) k (shift c 1) = cntF F (k + 1) c
  | [] => rfl
  | t :: F => by
    rw [cntF_cons, ← cnt_step c k F]
    show cntF (Tr.rec (motive := fun _ => List Tr) (step (2 ^ c 0) F) (step (2 ^ c 0) F) _ t) _ _ = _
    induction t with
    | nil => simp [Tr.cnt]
    | one => simp [Tr.cnt]
    | cons m s t _ ih =>
      show cntF (Bool.rec _ (s :: _) (Nat.beq (Nat.land m (2 ^ c 0)) 0)) _ _ = _
      rw [beq_bit, Tr.cnt]
      cases m.testBit (c 0)
      · show cntF (s :: _) _ _ = _
        rw [cntF_cons, ih]; simp; omega
      · exact ih.trans (by simp)

theorem fits_codes' (c : ℕ → ℕ) : ∀ F : List Tr, fits c (codes F) = cntF F 0 c
  | [] => rfl
  | t :: F => by
    classical
    rw [cntF_cons, ← fits_codes' c F]
    show fits c (Tr.rec (motive := fun _ => List ℕ) (codes F) (codes F) _ t) = _
    induction t with
    | nil => simp [Tr.cnt]
    | one => simp [Tr.cnt]
    | cons m s t _ ih =>
      show fits c (m :: _) = _
      rw [fits_cons, ih, Tr.cnt]; omega

/-! ### does any pattern fit -/

def Tr.Hit : Tr → ℕ → (ℕ → ℕ) → Prop
  | .nil, _, _ => False
  | .one, _, _ => True
  | .cons m _ t, 0, c => Fit c m ∨ t.Hit 0 c
  | .cons m s t, k + 1, c => (m.testBit (c 0) = false ∧ s.Hit k (shift c 1)) ∨ t.Hit (k + 1) c

/-- no pattern of the trees fits -/
def Miss (F : List Tr) (k : ℕ) (c : ℕ → ℕ) : Prop := ∀ t ∈ F, ¬ t.Hit k c

theorem Miss.step {c : ℕ → ℕ} {k : ℕ} : ∀ {F : List Tr}, Miss F (k + 1) c → Miss (step (2 ^ c 0) F) k (shift c 1)
  | [], _ => fun _ h => by simp [Wheel.step] at h
  | t :: F, h => by
    have ihF := Miss.step (F := F) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have ht := h t (List.mem_cons_self ..)
    show Miss (Tr.rec (motive := fun _ => List Tr) (Wheel.step (2 ^ c 0) F) (Wheel.step (2 ^ c 0) F) _ t) _ _
    clear h
    induction t with
    | nil => exact ihF
    | one => exact ihF
    | cons m s t _ ih =>
      rw [Tr.Hit, not_or] at ht
      show Miss (Bool.rec _ (s :: _) (Nat.beq (Nat.land m (2 ^ c 0)) 0)) _ _
      rw [beq_bit]
      cases hm : m.testBit (c 0)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact fun h' => ht.1 ⟨hm, h'⟩
        · exact ih ht.2 x hx
      · exact ih ht.2

theorem Miss.ones {c : ℕ → ℕ} {k : ℕ} : ∀ {F : List Tr}, Miss F k c → ones? F = false
  | [], _ => rfl
  | t :: F, h => by
    have ihF := Miss.ones (F := F) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have ht := h t (List.mem_cons_self ..)
    cases t with
    | nil => exact ihF
    | one => exact absurd trivial ht
    | cons m s t => exact ihF

theorem Miss.codes {c : ℕ → ℕ} : ∀ {F : List Tr}, Miss F 0 c → ∀ K ∈ codes F, ¬ Fit c K
  | [], _, _, h => by simp [Wheel.codes] at h
  | t :: F, h, K, hK => by
    have ihF := Miss.codes (F := F) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have ht := h t (List.mem_cons_self ..)
    change K ∈ (Tr.rec (motive := fun _ => List ℕ) (Wheel.codes F) (Wheel.codes F) _ t : List ℕ) at hK
    clear h
    induction t with
    | nil => exact ihF K hK
    | one => exact ihF K hK
    | cons m s t _ ih =>
      rw [Tr.Hit, not_or] at ht
      rcases List.mem_cons.mp (show K ∈ m :: _ from hK) with rfl | hK
      · exact ht.1
      · exact ih ht.2 hK

/-! ### the size of the codes -/

def Tr.Lt (B : ℕ) : Tr → ℕ → Prop
  | .nil, _ => True
  | .one, _ => True
  | .cons m _ t, 0 => m < B ∧ t.Lt B 0
  | .cons _ s t, k + 1 => s.Lt B k ∧ t.Lt B (k + 1)

def LtF (B : ℕ) (F : List Tr) (k : ℕ) : Prop := ∀ t ∈ F, t.Lt B k

theorem LtF.step {B b k : ℕ} : ∀ {F : List Tr}, LtF B F (k + 1) → LtF B (step b F) k
  | [], _ => fun _ h => by simp [Wheel.step] at h
  | t :: F, h => by
    have ihF := LtF.step (b := b) (F := F) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have ht := h t (List.mem_cons_self ..)
    show LtF B (Tr.rec (motive := fun _ => List Tr) (Wheel.step b F) (Wheel.step b F) _ t) _
    clear h
    induction t with
    | nil => exact ihF
    | one => exact ihF
    | cons m s t _ ih =>
      show LtF B (Bool.rec _ (s :: _) (Nat.beq (Nat.land m b) 0)) _
      cases Nat.beq (Nat.land m b) 0
      · exact ih ht.2
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ht.1
        · exact ih ht.2 x hx

theorem LtF.codes {B : ℕ} : ∀ {F : List Tr}, LtF B F 0 → ∀ K ∈ codes F, K < B
  | [], _, _, h => by simp [Wheel.codes] at h
  | t :: F, h, K, hK => by
    have ihF := LtF.codes (F := F) (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have ht := h t (List.mem_cons_self ..)
    change K ∈ (Tr.rec (motive := fun _ => List ℕ) (Wheel.codes F) (Wheel.codes F) _ t : List ℕ) at hK
    clear h
    induction t with
    | nil => exact ihF K hK
    | one => exact ihF K hK
    | cons m s t _ ih =>
      rcases List.mem_cons.mp (show K ∈ m :: _ from hK) with rfl | hK
      · exact ht.1
      · exact ih ht.2 hK

/-! ### building the tree -/

/-- change by `f` the subtree at the branch `m0`, or add that branch -/
noncomputable def put (m0 : ℕ) (f : Tr → Tr) (t : Tr) : Tr :=
  Tr.rec (motive := fun _ => Tr) (.cons m0 (f .nil) .nil) .one
    (fun m s t _ r => Bool.rec (motive := fun _ => Tr) (.cons m s r) (.cons m (f s) t) (Nat.beq m m0)) t

theorem put_cons (m0 : ℕ) (f : Tr → Tr) (m : ℕ) (s t : Tr) :
    put m0 f (.cons m s t) = if m = m0 then .cons m0 (f s) t else .cons m s (put m0 f t) := by
  show Bool.rec (motive := fun _ => Tr) (.cons m s (put m0 f t)) (.cons m (f s) t) (Nat.beq m m0) = _
  cases h : Nat.beq m m0
  · rw [ite_eq_right (fun h' => by rw [Nat.beq_eq.mpr h'] at h; simp at h)]
  · have := Nat.eq_of_beq_eq_true h
    rw [ite_eq_left this, this]

/-- put a pattern into a tree with `k` branching levels -/
noncomputable def ins (k : ℕ) : ℕ → Tr → Tr :=
  Nat.rec (motive := fun _ => ℕ → Tr → Tr) (fun K t => .cons K .nil t)
    (fun _ ih K t => put (Nat.land K 31) (ih (Nat.shiftRight K 5)) t) k

/-- add `K` at the bottom, unless `one` is there -/
noncomputable def keep (K : ℕ) (t : Tr) : Tr :=
  Tr.rec (motive := fun _ => Tr) (.cons K .nil .nil) .one (fun m s t _ _ => .cons K .nil (.cons m s t)) t

/-- the same for forbidden patterns: once everything is allowed, the tree is `one` -/
noncomputable def insC (k : ℕ) : ℕ → Tr → Tr :=
  Nat.rec (motive := fun _ => ℕ → Tr → Tr) (fun K t => Bool.rec (motive := fun _ => Tr) (keep K t) .one (Nat.beq K 0))
    (fun _ ih K t => Bool.rec (motive := fun _ => Tr) (put (Nat.land K 31) (ih (Nat.shiftRight K 5)) t) .one (Nat.beq K 0)) k

noncomputable def build (k : ℕ) (l : List ℕ) : Tr := List.rec (motive := fun _ => Tr) .nil (fun K _ r => ins k K r) l
noncomputable def buildC (k : ℕ) (l : List ℕ) : Tr := List.rec (motive := fun _ => Tr) .nil (fun K _ r => insC k K r) l

/-- no `one` inside -/
def Tr.NoOne : Tr → Prop
  | .nil => True
  | .one => False
  | .cons _ s t => s.NoOne ∧ t.NoOne

theorem low5 {K a : ℕ} (ha : a < 5) : (Nat.land K 31).testBit a = K.testBit a := by
  show (K &&& (2 ^ 5 - 1)).testBit a = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]; simp [ha]

theorem cnt_nil : ∀ (k : ℕ) (c : ℕ → ℕ), Tr.nil.cnt k c = 0 := fun _ _ => by simp [Tr.cnt]

theorem cnt_cons (m : ℕ) (s t : Tr) (k : ℕ) (c : ℕ → ℕ) : (Tr.cons m s t).cnt (k + 1) c =
    t.cnt (k + 1) c + if m.testBit (c 0) = false then s.cnt k (shift c 1) else 0 := by rw [Tr.cnt]

theorem ins_noOne : ∀ (k K : ℕ) (t : Tr), t.NoOne → (ins k K t).NoOne
  | 0, _, _, h => ⟨trivial, h⟩
  | k + 1, K, t, h => by
    show (put (Nat.land K 31) (ins k (Nat.shiftRight K 5)) t).NoOne
    induction t with
    | nil => exact ⟨ins_noOne k _ .nil trivial, trivial⟩
    | one => exact h
    | cons m s t _ ih =>
      rw [put_cons]; split_ifs
      · exact ⟨ins_noOne k _ s h.1, h.2⟩
      · exact ⟨h.1, ih h.2⟩

open Classical in
theorem cnt_ins : ∀ (k K : ℕ) (t : Tr) (c : ℕ → ℕ), (∀ u, c u < 5) → t.NoOne → (ins k K t).cnt k c = t.cnt k c + if Fit c K then 1 else 0
  | 0, K, t, c, _, _ => by show (Tr.cons _ _ _).cnt _ _ = _; rw [Tr.cnt]
  | k + 1, K, t, c, hc, h => by
    have key : ∀ s : Tr, s.NoOne → (if (Nat.land K 31).testBit (c 0) = false then (ins k (Nat.shiftRight K 5) s).cnt k (shift c 1) else 0) =
        (if (Nat.land K 31).testBit (c 0) = false then s.cnt k (shift c 1) else 0) + if Fit c K then 1 else 0 := by
      intro s hs
      rw [low5 (hc 0), cnt_ins k _ s (shift c 1) (fun u => hc _) hs]
      have e := fit_shift c K
      by_cases h1 : K.testBit (c 0) = false
      · by_cases h2 : Fit (shift c 1) (Nat.shiftRight K 5)
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h2, ite_eq_left (e.mpr ⟨h1, h2⟩)]
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (e.mp h).2)]
      · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right (fun h => h1 (e.mp h).1)]
    show (put (Nat.land K 31) (ins k (Nat.shiftRight K 5)) t).cnt _ _ = _
    induction t with
    | nil =>
      show (Tr.cons (Nat.land K 31) (ins k (Nat.shiftRight K 5) .nil) .nil).cnt (k + 1) c = _
      rw [cnt_cons, cnt_nil, key .nil trivial]; simp [cnt_nil]
    | one => exact h.elim
    | cons m s t _ ih =>
      rw [put_cons]
      by_cases h' : m = Nat.land K 31
      · rw [ite_eq_left h', cnt_cons, cnt_cons, h', key s h.1]; omega
      · rw [ite_eq_right h', cnt_cons, ih h.2, cnt_cons]; omega

theorem build_noOne (k : ℕ) : ∀ l, (build k l).NoOne
  | [] => trivial
  | K :: l => ins_noOne k K _ (build_noOne k l)

theorem cnt_build (k : ℕ) (c : ℕ → ℕ) (hc : ∀ u, c u < 5) : ∀ l, (build k l).cnt k c = fits c l
  | [] => cnt_nil k c
  | K :: l => by
    classical
    show (ins k K (build k l)).cnt k c = _
    rw [cnt_ins k K _ c hc (build_noOne k l), cnt_build k c hc l, fits_cons]

theorem hit_insC : ∀ (k K : ℕ) (t : Tr) (c : ℕ → ℕ), (∀ u, c u < 5) → (insC k K t).Hit k c → Fit c K ∨ t.Hit k c := by
  have h0 : ∀ (K : ℕ) (x y : Tr) (k : ℕ) (c : ℕ → ℕ), (Bool.rec (motive := fun _ => Tr) x y (Nat.beq K 0)).Hit k c → Fit c K ∨ x.Hit k c := by
    intro K x y k c h
    cases h' : Nat.beq K 0
    · rw [h'] at h; exact Or.inr h
    · rw [Nat.eq_of_beq_eq_true h']; exact Or.inl (fit_zero c)
  intro k
  induction k with
  | zero =>
    intro K t c _ h
    rcases h0 K _ _ _ _ h with h | h
    · exact Or.inl h
    · cases t with
      | one => exact Or.inr (by simp [Tr.Hit])
      | nil => change (Tr.cons _ _ _).Hit _ _ at h; rw [Tr.Hit] at h; exact h
      | cons m s t => change (Tr.cons _ _ _).Hit _ _ at h; rw [Tr.Hit] at h; exact h
  | succ k ihk =>
    intro K t c hc h
    rcases h0 K _ _ _ _ h with h | h
    · exact Or.inl h
    have key : ∀ s : Tr, (Nat.land K 31).testBit (c 0) = false → (insC k (Nat.shiftRight K 5) s).Hit k (shift c 1) →
        Fit c K ∨ s.Hit k (shift c 1) := by
      intro s h1 h2
      rw [low5 (hc 0)] at h1
      rcases ihk _ s _ (fun u => hc _) h2 with h | h
      · exact Or.inl ((fit_shift c K).mpr ⟨h1, h⟩)
      · exact Or.inr h
    change (put (Nat.land K 31) (insC k (Nat.shiftRight K 5)) t).Hit (k + 1) c at h
    clear h0
    revert h
    suffices H : ∀ t : Tr, (put (Nat.land K 31) (insC k (Nat.shiftRight K 5)) t).Hit (k + 1) c → Fit c K ∨ t.Hit (k + 1) c from H t
    intro t h
    induction t with
    | nil =>
      change (Tr.cons (Nat.land K 31) (insC k (Nat.shiftRight K 5) .nil) .nil).Hit (k + 1) c at h
      rw [Tr.Hit] at h
      rcases h with ⟨h1, h2⟩ | h
      · rcases key .nil h1 h2 with h | h
        · exact Or.inl h
        · exact absurd h (by simp [Tr.Hit])
      · exact absurd h (by simp [Tr.Hit])
    | one => exact Or.inr (by simp [Tr.Hit])
    | cons m s t _ ih =>
      rw [put_cons] at h
      split_ifs at h with e
      · rw [Tr.Hit] at h ⊢
        rcases h with ⟨h1, h2⟩ | h
        · rcases key s h1 h2 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨e ▸ h1, h⟩)
        · exact Or.inr (Or.inr h)
      · rw [Tr.Hit] at h ⊢
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · rcases ih h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inr h)

theorem hit_buildC (k : ℕ) (c : ℕ → ℕ) (hc : ∀ u, c u < 5) : ∀ l, fits c l = 0 → ¬ (buildC k l).Hit k c
  | [], _ => by simp [buildC, Tr.Hit]
  | K :: l, h => by
    classical
    rw [fits_cons] at h
    intro h'
    rcases hit_insC k K _ c hc h' with h1 | h1
    · rw [ite_eq_left h1] at h; omega
    · exact hit_buildC k c hc l (by omega) h1

theorem lt_put {B k m0 : ℕ} {f : Tr → Tr} (hf : ∀ s : Tr, s.Lt B k → (f s).Lt B k) : ∀ t : Tr, t.Lt B (k + 1) → (put m0 f t).Lt B (k + 1)
  | .nil, _ => ⟨hf _ (by simp [Tr.Lt]), by simp [Tr.Lt]⟩
  | .one, _ => by simp [put, Tr.Lt]
  | .cons m s t, h => by
    rw [put_cons]; split_ifs
    · exact ⟨hf _ h.1, h.2⟩
    · exact ⟨h.1, lt_put hf t h.2⟩

theorem shift_lt {B k K : ℕ} (h : K < B * 2 ^ (5 * (k + 1))) : Nat.shiftRight K 5 < B * 2 ^ (5 * k) := by
  show K >>> 5 < _
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by norm_num), Nat.mul_assoc, ← pow_add]; exact h

theorem lt_ins {B : ℕ} : ∀ (k K : ℕ) (t : Tr), K < B * 2 ^ (5 * k) → t.Lt B k → (ins k K t).Lt B k
  | 0, K, t, h, ht => ⟨by simpa using h, ht⟩
  | k + 1, _, t, h, ht => lt_put (fun s hs => lt_ins k _ s (shift_lt h) hs) t ht

theorem lt_insC {B : ℕ} : ∀ (k K : ℕ) (t : Tr), K < B * 2 ^ (5 * k) → t.Lt B k → (insC k K t).Lt B k
  | 0, K, t, h, ht => by
    show (Bool.rec (motive := fun _ => Tr) (keep K t) .one (Nat.beq K 0)).Lt _ _
    cases Nat.beq K 0
    · cases t with
      | one => simp [keep, Tr.Lt]
      | nil => exact ⟨by simpa using h, ht⟩
      | cons m s t => exact ⟨by simpa using h, ht⟩
    · simp [Tr.Lt]
  | k + 1, K, t, h, ht => by
    show (Bool.rec (motive := fun _ => Tr) (put (Nat.land K 31) (insC k (Nat.shiftRight K 5)) t) .one (Nat.beq K 0)).Lt _ _
    cases Nat.beq K 0
    · exact lt_put (fun s hs => lt_insC k _ s (shift_lt h) hs) t ht
    · simp [Tr.Lt]

theorem lt_build {B k : ℕ} : ∀ l : List ℕ, (∀ K ∈ l, K < B * 2 ^ (5 * k)) → (build k l).Lt B k
  | [], _ => by simp [build, Tr.Lt]
  | K :: l, h => lt_ins k K _ (h K (List.mem_cons_self ..)) (lt_build l (fun K h' => h K (List.mem_cons_of_mem _ h')))

theorem lt_buildC {B k : ℕ} : ∀ l : List ℕ, (∀ K ∈ l, K < B * 2 ^ (5 * k)) → (buildC k l).Lt B k
  | [], _ => by simp [buildC, Tr.Lt]
  | K :: l, h => lt_insC k K _ (h K (List.mem_cons_self ..)) (lt_buildC l (fun K h' => h K (List.mem_cons_of_mem _ h')))
end FCT.Wheel

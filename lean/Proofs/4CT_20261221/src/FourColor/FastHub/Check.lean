import FourColor.FastHub.Bits
import FourColor.HubCap
set_option autoImplicit false
namespace FourColor.FastHub

/-- A rule with its comparison and meet codes. -/
abbrev Rule := Part × ℕ × ℕ

/-- The packing constants of a hub arity. -/
structure Kc where
  lw : ℕ
  kw : ℕ
  rw : ℕ

/-- The constants are those of arity `n`. -/
def Kc.Ok (n : ℕ) (K : Kc) : Prop := K.lw = lowW n ∧ K.kw = kindW n ∧ K.rw = restW n

/-- A rule's codes are right for arity `n`. -/
def RuleOk (n : ℕ) (r : Rule) : Prop := r.1.size ≤ n ∧ r.2.1 = codeC n r.1 ∧ r.2.2 = codeM n r.1
/-- All rules of a list are right for arity `n`. -/
def RulesOk (n : ℕ) (l : List Rule) : Prop := ∀ r ∈ l, RuleOk n r

/-- Result of sorting packed rules. -/
structure SR where
  n : ℕ
  st : List Rule

/-- `sortDrulesRec` on packed rules. -/
def sortBR (lw a : ℕ) (l : List Rule) : ℕ → List Rule → SR :=
  @List.rec Rule (fun _ => ℕ → List Rule → SR) (fun k acc => ⟨k, acc⟩)
    (fun x _ ih k acc => match cmpB lw a x.2.1 with
      | .subset => ih (Nat.succ k) acc
      | .straddle => ih k (x :: acc)
      | .disjoint => ih k acc) l

/-- `sortDrules` on packed rules. -/
def sortB (lw a : ℕ) (l : List Rule) : SR := sortBR lw a l 0 []

/-- `pruneUnfit` on packed rules. -/
def pruneB (lw a : ℕ) (l : List Rule) : Option (List Rule) :=
  @List.rec Rule (fun _ => Option (List Rule)) (some [])
    (fun r _ ih => match cmpB lw a r.2.1 with
      | .subset => none
      | .disjoint => ih
      | .straddle => match ih with | none => none | some ru' => some (r :: ru')) l

/-- Length, by the list recursor. -/
def lenB (l : List Rule) : ℕ := @List.rec Rule (fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l

theorem lenB_eq (l : List Rule) : lenB l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => show Nat.succ (lenB l) = _; rw [ih]; rfl

theorem sortBR_nil (lw a k : ℕ) (acc : List Rule) : sortBR lw a [] k acc = ⟨k, acc⟩ := rfl
theorem sortBR_cons (lw a k : ℕ) (x : Rule) (l acc : List Rule) :
    sortBR lw a (x :: l) k acc = (match cmpB lw a x.2.1 with
      | .subset => sortBR lw a l (Nat.succ k) acc
      | .straddle => sortBR lw a l k (x :: acc)
      | .disjoint => sortBR lw a l k acc) := rfl
theorem pruneB_nil (lw a : ℕ) : pruneB lw a [] = some [] := rfl
theorem pruneB_cons (lw a : ℕ) (r : Rule) (l : List Rule) :
    pruneB lw a (r :: l) = (match cmpB lw a r.2.1 with
      | .subset => none
      | .disjoint => pruneB lw a l
      | .straddle => match pruneB lw a l with | none => none | some ru' => some (r :: ru')) := rfl

theorem RulesOk.cons {n : ℕ} {r : Rule} {l : List Rule} (hr : RuleOk n r) (hl : RulesOk n l) :
    RulesOk n (r :: l) := by
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx
  · exact hr
  · exact hl x hx
theorem RulesOk.tail {n : ℕ} {r : Rule} {l : List Rule} (h : RulesOk n (r :: l)) : RulesOk n l :=
  fun x hx => h x (List.mem_cons_of_mem _ hx)
theorem RulesOk.head {n : ℕ} {r : Rule} {l : List Rule} (h : RulesOk n (r :: l)) : RuleOk n r :=
  h r List.mem_cons_self
theorem RulesOk.nil (n : ℕ) : RulesOk n [] := fun _ h => by simp at h

/-- The packed comparison of a part with a rule. -/
theorem cmpB_rule {n : ℕ} {P : Part} (hP : P.size = n) {r : Rule} (hr : RuleOk n r) :
    cmpB (lowW n) (codeQ n P) r.2.1 = P.cmp r.1 := by
  rw [hr.2.1]; exact cmpB_part n P r.1 hP hr.1

theorem sortBR_sim {n : ℕ} {P : Part} (hP : P.size = n) :
    ∀ (l : List Rule) (k : ℕ) (acc : List Rule), RulesOk n l → RulesOk n acc →
      (sortBR (lowW n) (codeQ n P) l k acc).n = (sortDrulesRec P k (acc.map Prod.fst) (l.map Prod.fst)).nbForced ∧
      (sortBR (lowW n) (codeQ n P) l k acc).st.map Prod.fst =
        (sortDrulesRec P k (acc.map Prod.fst) (l.map Prod.fst)).straddling ∧
      RulesOk n (sortBR (lowW n) (codeQ n P) l k acc).st
  | [], k, acc, _, hacc => ⟨rfl, rfl, hacc⟩
  | x :: l, k, acc, hl, hacc => by
    rw [sortBR_cons, cmpB_rule hP hl.head, List.map_cons, sortDrulesRec]
    rcases P.cmp x.1 with _ | _ | _
    · exact sortBR_sim hP l k acc hl.tail hacc
    · exact sortBR_sim hP l k (x :: acc) hl.tail (hacc.cons hl.head)
    · exact sortBR_sim hP l (k + 1) acc hl.tail hacc

theorem sortB_sim {n : ℕ} {P : Part} (hP : P.size = n) (l : List Rule) (hl : RulesOk n l) :
      (sortB (lowW n) (codeQ n P) l).n = (sortDrules P (l.map Prod.fst)).nbForced ∧
      (sortB (lowW n) (codeQ n P) l).st.map Prod.fst = (sortDrules P (l.map Prod.fst)).straddling ∧
      RulesOk n (sortB (lowW n) (codeQ n P) l).st :=
  sortBR_sim hP l 0 [] hl (RulesOk.nil n)

theorem pruneB_sim {n : ℕ} {P : Part} (hP : P.size = n) :
    ∀ (l : List Rule), RulesOk n l →
      (pruneB (lowW n) (codeQ n P) l).map (List.map Prod.fst) = pruneUnfit P (l.map Prod.fst) ∧
      ∀ e, pruneB (lowW n) (codeQ n P) l = some e → RulesOk n e
  | [], _ => ⟨rfl, fun e h => by cases h; exact RulesOk.nil n⟩
  | x :: l, hl => by
    obtain ⟨ih1, ih2⟩ := pruneB_sim hP l hl.tail
    rw [pruneB_cons, cmpB_rule hP hl.head, List.map_cons, pruneUnfit]
    rcases P.cmp x.1 with _ | _ | _
    · exact ⟨ih1, ih2⟩
    · simp only
      cases h : pruneB (lowW n) (codeQ n P) l with
      | none => rw [h] at ih1; simp only [Option.map_none] at ih1; rw [← ih1]; simp
      | some e =>
        rw [h] at ih1; simp only [Option.map_some] at ih1; rw [← ih1]
        refine ⟨rfl, ?_⟩
        intro e' he'; cases he'; exact (ih2 e h).cons hl.head
    · exact ⟨rfl, fun e h => by cases h⟩

/-! ### The packed two-sided search -/

/-- One side of the packed search: `DSide` with the code of its part. -/
structure BS where
  part : Part
  code : ℕ
  target : List Rule
  source : List Rule
  excluded : List Rule

/-- The side the packed side stands for. -/
def BS.toD (s : BS) : DSide :=
  ⟨s.part, s.target.map Prod.fst, s.source.map Prod.fst, s.excluded.map Prod.fst⟩

/-- A packed side is well formed for arity `n`. -/
def BS.Ok (n : ℕ) (s : BS) : Prop :=
  s.part.size = n ∧ s.code = codeQ n s.part ∧ RulesOk n s.target ∧ RulesOk n s.source ∧
    RulesOk n s.excluded

/-- Type of the recursive call. -/
abbrev KB := BS → BS → ℕ → ℕ → Bool

/-- The leaf of a branch, with the four sorts already made. -/
def leaf2B (redc : Part → ℕ → Bool) (ih : KB) (q q2 : Part) (c c2 : ℕ) (e₁ e₂ : List Rule) (i nt : ℕ)
    (a1 a2 a3 a4 : SR) : Bool :=
  match a1.n + (a2.n + nt) - (a3.n + a4.n) with
  | 0 => redc q c
  | nt' + 1 => ih ⟨q, c, a3.st, a1.st, e₁⟩ ⟨q2, c2, a4.st, a2.st, e₂⟩ i nt'

/-- Second pruning of a branch. -/
def pr2B (K : Kc) (redc : Part → ℕ → Bool) (ih : KB) (s₁ s₂ : BS) (rt₁ : List Rule) (q q2 : Part)
    (c c2 : ℕ) (e₁ : List Rule) (i nt : ℕ) : Bool :=
  match pruneB K.lw c2 s₂.excluded with
  | none => true
  | some e₂ => leaf2B redc ih q q2 c c2 e₁ e₂ i nt (sortB K.lw c s₁.source) (sortB K.lw c2 s₂.source)
      (sortB K.lw c rt₁) (sortB K.lw c2 s₂.target)

/-- First pruning of a branch. -/
def pr1B (K : Kc) (redc : Part → ℕ → Bool) (ih : KB) (s₁ s₂ : BS) (rt₁ : List Rule) (q q2 : Part)
    (c c2 : ℕ) (i nt : ℕ) : Bool :=
  match pruneB K.lw c s₁.excluded with
  | none => true
  | some e₁ => pr2B K redc ih s₁ s₂ rt₁ q q2 c c2 e₁ i nt

/-- The branch on the meet of the first side with its rule `r`. -/
def meetBrB (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (ih : KB) (s₁ s₂ : BS) (r : Rule)
    (rt₁ : List Rule) (i nt : ℕ) (c : ℕ) : Bool :=
  pr1B K redc ih s₁ s₂ rt₁ (s₁.part.meet r.1) ((s₁.part.meet r.1).rot i) c (rotB n i c) i nt

/-- A node whose first side has the rule `r` left. -/
def branchB (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (ih : KB) (s₁ s₂ : BS) (r : Rule)
    (rt₁ : List Rule) (i nt : ℕ) : Bool :=
  cond (Nat.blt (lenB rt₁ + lenB s₂.target) nt) true
    (cond (isD (cmpB K.lw s₁.code r.2.1)) false
      (meetBrB n K redc ih s₁ s₂ r rt₁ i nt (meetB K.kw K.rw s₁.code r.2.2)) &&
     ih ⟨s₁.part, s₁.code, rt₁, s₁.source, r :: s₁.excluded⟩ s₂ i nt)

/-- A node whose first side has no rule left. -/
def swapB (n : ℕ) (ih : KB) (s₁ s₂ : BS) (i nt : ℕ) : Bool :=
  match s₂.target with
  | [] => true
  | _ :: _ => ih s₂ s₁ (n - i) nt

/-- One node of the search. -/
def nodeB (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (ih : KB) (s₁ s₂ : BS) (i nt : ℕ) : Bool :=
  match s₁.target with
  | [] => swapB n ih s₁ s₂ i nt
  | r :: rt₁ => branchB n K redc ih s₁ s₂ r rt₁ i nt

/-- `check2Dbound2Rec` on packed sides. -/
def chk2Rec (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (m : ℕ) : KB :=
  @Nat.rec (fun _ => KB) (fun _ _ _ _ => false) (fun _ ih => nodeB n K redc ih) m

theorem RulesOk.map_mem {n : ℕ} {l : List Rule} {r : Rule} (h : RulesOk n l) (hr : r ∈ l) :
    RuleOk n r := h r hr

theorem chk2Rec_sound (n : ℕ) (K : Kc) (hK : K.Ok n) (redc : Part → ℕ → Bool) (redp : Part → Bool)
    (hred : ∀ q, q.size = n → redc q (codeQ n q) = true → redp q = true) :
    ∀ (m : ℕ) (s₁ s₂ : BS) (i nt : ℕ), s₁.Ok n → s₂.Ok n → i ≤ n →
      chk2Rec n K redc m s₁ s₂ i nt = true → check2Dbound2Rec n redp m s₁.toD s₂.toD i nt = true := by
  obtain ⟨lw, kw, rw⟩ := K
  obtain ⟨h1, h2, h3⟩ := hK
  simp only at h1 h2 h3
  subst h1 h2 h3
  intro m
  induction m with
  | zero => intro s₁ s₂ i nt _ _ _ h; exact absurd h (by simp [chk2Rec])
  | succ m ih =>
    intro s₁ s₂ i nt hs₁ hs₂ hi h
    change nodeB n _ redc (chk2Rec n _ redc m) s₁ s₂ i nt = true at h
    obtain ⟨P1, c1, T1, S1, E1⟩ := s₁
    obtain ⟨P2, c2, T2, S2, E2⟩ := s₂
    obtain ⟨hP1, hc1, hT1, hS1, hE1⟩ := hs₁
    obtain ⟨hP2, hc2, hT2, hS2, hE2⟩ := hs₂
    simp only at hP1 hc1 hT1 hS1 hE1 hP2 hc2 hT2 hS2 hE2
    subst hc1 hc2
    rw [check2Dbound2Rec]
    cases T1 with
    | nil =>
      cases T2 with
      | nil => simp [BS.toD]
      | cons r2 rt2 =>
        simp only [BS.toD, List.map_nil, List.map_cons]
        exact ih ⟨P2, _, r2 :: rt2, S2, E2⟩ ⟨P1, _, [], S1, E1⟩ (n - i) nt
          ⟨hP2, rfl, hT2, hS2, hE2⟩ ⟨hP1, rfl, hT1, hS1, hE1⟩ (by omega) h
    | cons r rt₁ =>
      change branchB n _ redc (chk2Rec n _ redc m) ⟨P1, codeQ n P1, r :: rt₁, S1, E1⟩
        ⟨P2, codeQ n P2, T2, S2, E2⟩ r rt₁ i nt = true at h
      simp only [BS.toD, List.map_cons, List.length_map]
      simp only [branchB, lenB_eq] at h
      by_cases hlt : rt₁.length + T2.length < nt
      · simp [hlt]
      · rw [if_neg hlt]
        have hb : Nat.blt (rt₁.length + T2.length) nt = false := by
          cases hbt : Nat.blt (rt₁.length + T2.length) nt with
          | false => rfl
          | true => rw [Nat.blt_eq] at hbt; exact absurd hbt hlt
        rw [hb, Bool.cond_false, Bool.and_eq_true] at h
        obtain ⟨hA, hB⟩ := h
        rw [Bool.and_eq_true]
        refine ⟨?_, ih ⟨P1, codeQ n P1, rt₁, S1, r :: E1⟩ ⟨P2, codeQ n P2, T2, S2, E2⟩ i nt
          ⟨hP1, rfl, hT1.tail, hS1, hE1.cons hT1.head⟩ ⟨hP2, rfl, hT2, hS2, hE2⟩ hi hB⟩
        have hr := hT1.head
        rw [cmpB_rule hP1 hr] at hA
        cases hd : isD (P1.cmp r.1) with
        | true => rw [hd] at hA; exact absurd hA (by simp)
        | false =>
        rw [hd, Bool.cond_false, hr.2.2, ← codeQ_meet n P1 r.1 hP1 hr.1 hd] at hA
        have hq : (P1.meet r.1).size = n := by rw [Part.size_meet, hP1]
        have hq2 : ((P1.meet r.1).rot i).size = n := by rw [Part.size_rot, hq]
        simp only [meetBrB] at hA
        rw [← codeQ_rot n i _ hq hi] at hA
        generalize P1.meet r.1 = q at hA hq hq2 ⊢
        obtain ⟨hp1, hp1ok⟩ := pruneB_sim hq E1 hE1
        obtain ⟨hp2, hp2ok⟩ := pruneB_sim hq2 E2 hE2
        simp only [pr1B] at hA
        cases he1 : pruneB (lowW n) (codeQ n q) E1 with
        | none => rw [he1] at hp1; rw [← hp1]; rfl
        | some e₁ =>
        rw [he1] at hp1 hA; rw [← hp1]
        simp only [pr2B] at hA
        cases he2 : pruneB (lowW n) (codeQ n (q.rot i)) E2 with
        | none => rw [he2] at hp2; rw [← hp2]; rfl
        | some e₂ =>
        rw [he2] at hp2 hA; rw [← hp2]
        simp only [Option.map_some]
        obtain ⟨a1n, a1st, a1ok⟩ := sortB_sim hq S1 hS1
        obtain ⟨a2n, a2st, a2ok⟩ := sortB_sim hq2 S2 hS2
        obtain ⟨a3n, a3st, a3ok⟩ := sortB_sim hq rt₁ hT1.tail
        obtain ⟨a4n, a4st, a4ok⟩ := sortB_sim hq2 T2 hT2
        simp only [leaf2B] at hA
        rw [a1n, a2n, a3n, a4n] at hA
        generalize (sortDrules q (S1.map Prod.fst)).nbForced + ((sortDrules (q.rot i) (S2.map Prod.fst)).nbForced + nt) -
          ((sortDrules q (rt₁.map Prod.fst)).nbForced + (sortDrules (q.rot i) (T2.map Prod.fst)).nbForced) = k at hA ⊢
        cases k with
        | zero => exact hred q hq hA
        | succ nt' =>
          have := ih _ _ i nt' ⟨hq, rfl, a3ok, a1ok, hp1ok e₁ he1⟩ ⟨hq2, rfl, a4ok, a2ok, hp2ok e₂ he2⟩ hi hA
          simp only [BS.toD, a1st, a2st, a3st, a4st] at this
          exact this

/-- `check2Dbound2` once the four sorts are made. -/
def fast2e (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (p q : Part) (pc c2 i : ℕ) (b : ℤ)
    (a1 a2 a3 a4 : SR) : Bool :=
  match ((a1.n : ℤ) + (a2.n : ℤ)) - ((a3.n : ℤ) + (a4.n : ℤ)) + b with
  | .ofNat nt => chk2Rec n K redc (lenB a3.st + (lenB a4.st + 3)) ⟨p, pc, a3.st, a1.st, []⟩
      ⟨q, c2, a4.st, a2.st, []⟩ i nt
  | .negSucc _ => false

/-- `check2Dbound2` once the codes are made. -/
def fast2c (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (tgt src : List Rule) (p : Part) (pc c2 i : ℕ)
    (b : ℤ) : Bool :=
  fast2e n K redc p (p.rot i) pc c2 i b (sortB K.lw pc src) (sortB K.lw c2 src) (sortB K.lw pc tgt)
    (sortB K.lw c2 tgt)

/-- `check2Dbound2` once the code of the part is made. -/
def fast2b (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (tgt src : List Rule) (p : Part) (pc i : ℕ)
    (b : ℤ) : Bool :=
  fast2c n K redc tgt src p pc (rotB n i pc) i b

/-- The packed `check2Dbound2`. -/
def fast2 (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (tgt src : List Rule) (p : Part) (i : ℕ)
    (b : ℤ) : Bool :=
  cond (Nat.beq p.size n && Nat.ble i n) (fast2b n K redc tgt src p (codeQ n p) i b) false

theorem fast2_sound {conv : Part → PRange × Part} {n : ℕ} (rf : DruleFork conv n) (K : Kc)
    (hK : K.Ok n) (redc : Part → ℕ → Bool) (redp : Part → Bool)
    (hred : ∀ q, q.size = n → redc q (codeQ n q) = true → redp q = true)
    (tgt src : List Rule) (ht : tgt.map Prod.fst = rf.target)
    (hs : src.map Prod.fst = rf.source) (htok : RulesOk n tgt) (hsok : RulesOk n src)
    (p : Part) (i : ℕ) (b : ℤ) (h : fast2 n K redc tgt src p i b = true) :
    check2Dbound2 redp rf p i b = true := by
  simp only [fast2] at h
  cases hc : (Nat.beq p.size n && Nat.ble i n) with
  | false => rw [hc] at h; exact absurd h (by simp)
  | true =>
  rw [hc, Bool.cond_true] at h
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hc
  obtain ⟨hp, hi⟩ := hc
  have hK' := hK
  obtain ⟨lw, kw, rw⟩ := K
  obtain ⟨h1, h2, h3⟩ := hK'
  simp only at h1 h2 h3
  subst h1 h2 h3
  have hq : (p.rot i).size = n := by rw [Part.size_rot, hp]
  simp only [fast2b, fast2c] at h
  rw [← codeQ_rot n i p hp hi] at h
  obtain ⟨a1n, a1st, a1ok⟩ := sortB_sim hp src hsok
  obtain ⟨a2n, a2st, a2ok⟩ := sortB_sim hq src hsok
  obtain ⟨a3n, a3st, a3ok⟩ := sortB_sim hp tgt htok
  obtain ⟨a4n, a4st, a4ok⟩ := sortB_sim hq tgt htok
  simp only [fast2e, lenB_eq] at h
  rw [a1n, a2n, a3n, a4n, hs, ht] at h
  rw [hs] at a1st a2st
  rw [ht] at a3st a4st
  rw [check2Dbound2]
  generalize ((sortDrules p rf.source).nbForced : ℤ) + ((sortDrules (p.rot i) rf.source).nbForced : ℤ) -
    (((sortDrules p rf.target).nbForced : ℤ) + ((sortDrules (p.rot i) rf.target).nbForced : ℤ)) + b = z at h ⊢
  cases z with
  | negSucc _ => exact absurd h (by simp)
  | ofNat nt =>
    have := chk2Rec_sound n _ hK redc redp hred _ _ _ i nt ⟨hp, rfl, a3ok, a1ok, RulesOk.nil n⟩
      ⟨hq, rfl, a4ok, a2ok, RulesOk.nil n⟩ hi h
    have e3 : (sortB (lowW n) (codeQ n p) tgt).st.length = (sortDrules p rf.target).straddling.length := by
      rw [← a3st, List.length_map]
    have e4 : (sortB (lowW n) (codeQ n (p.rot i)) tgt).st.length =
        (sortDrules (p.rot i) rf.target).straddling.length := by
      rw [← a4st, List.length_map]
    rw [e3, e4] at this
    simp only [BS.toD, a1st, a2st, a3st, a4st, List.map_nil] at this
    exact this

/-! ### The packed one-sided search -/

/-- Type of the recursive call of the one-sided search. -/
abbrev KB1 := Part → ℕ → List Rule → List Rule → List Rule → ℕ → Bool

/-- Leaf of a one-sided branch, with the two sorts made. -/
def leaf1B (redc : Part → ℕ → Bool) (ih : KB1) (q : Part) (c : ℕ) (e : List Rule) (nt : ℕ)
    (a1 a3 : SR) : Bool :=
  match a1.n + nt - a3.n with
  | 0 => redc q c
  | nt' + 1 => ih q c a3.st a1.st e nt'

/-- Pruning of a one-sided branch. -/
def pr1S (K : Kc) (redc : Part → ℕ → Bool) (ih : KB1) (q : Part) (c : ℕ) (rt rs ru : List Rule)
    (nt : ℕ) : Bool :=
  match pruneB K.lw c ru with
  | none => true
  | some e => leaf1B redc ih q c e nt (sortB K.lw c rs) (sortB K.lw c rt)

/-- A one-sided node with the rule `r` left. -/
def branch1B (K : Kc) (redc : Part → ℕ → Bool) (ih : KB1) (p : Part) (pc : ℕ) (r : Rule)
    (rt rs ru : List Rule) (nt : ℕ) : Bool :=
  cond (Nat.blt (lenB rt) nt) true
    (cond (isD (cmpB K.lw pc r.2.1)) false
      (pr1S K redc ih (p.meet r.1) (meetB K.kw K.rw pc r.2.2) rt rs ru nt) &&
     ih p pc rt rs (r :: ru) nt)

/-- One node of the one-sided search. -/
def node1B (K : Kc) (redc : Part → ℕ → Bool) (ih : KB1) (p : Part) (pc : ℕ) (rt rs ru : List Rule)
    (nt : ℕ) : Bool :=
  match rt with
  | [] => true
  | r :: rt' => branch1B K redc ih p pc r rt' rs ru nt

/-- `checkDbound2Rec` on packed rules. -/
def chk1Rec (K : Kc) (redc : Part → ℕ → Bool) (m : ℕ) : KB1 :=
  @Nat.rec (fun _ => KB1) (fun _ _ _ _ _ _ => false) (fun _ ih => node1B K redc ih) m

theorem chk1Rec_sound (n : ℕ) (K : Kc) (hK : K.Ok n) (redc : Part → ℕ → Bool) (redp : Part → Bool)
    (hred : ∀ q, q.size = n → redc q (codeQ n q) = true → redp q = true) :
    ∀ (m : ℕ) (p : Part) (rt rs ru : List Rule) (nt : ℕ), p.size = n → RulesOk n rt →
      RulesOk n rs → RulesOk n ru → chk1Rec K redc m p (codeQ n p) rt rs ru nt = true →
      checkDbound2Rec redp m p (rt.map Prod.fst) (rs.map Prod.fst) (ru.map Prod.fst) nt = true := by
  obtain ⟨lw, kw, rw⟩ := K
  obtain ⟨h1, h2, h3⟩ := hK
  simp only at h1 h2 h3
  subst h1 h2 h3
  intro m
  induction m with
  | zero => intro p rt rs ru nt _ _ _ _ h; exact absurd h (by simp [chk1Rec])
  | succ m ih =>
    intro p rt rs ru nt hp hrt hrs hru h
    change node1B _ redc (chk1Rec _ redc m) p (codeQ n p) rt rs ru nt = true at h
    cases rt with
    | nil => simp [checkDbound2Rec]
    | cons r rt =>
      simp only [node1B, branch1B, lenB_eq] at h
      simp only [List.map_cons, checkDbound2Rec, List.length_map]
      by_cases hlt : rt.length < nt
      · simp [hlt]
      · rw [if_neg hlt]
        have hb : Nat.blt rt.length nt = false := by
          cases hbt : Nat.blt rt.length nt with
          | false => rfl
          | true => rw [Nat.blt_eq] at hbt; exact absurd hbt hlt
        rw [hb, Bool.cond_false, Bool.and_eq_true] at h
        obtain ⟨hA, hB⟩ := h
        rw [Bool.and_eq_true]
        refine ⟨?_, ih p rt rs (r :: ru) nt hp hrt.tail hrs (hru.cons hrt.head) hB⟩
        have hr := hrt.head
        rw [cmpB_rule hp hr] at hA
        cases hd : isD (p.cmp r.1) with
        | true => rw [hd] at hA; exact absurd hA (by simp)
        | false =>
        rw [hd, Bool.cond_false, hr.2.2, ← codeQ_meet n p r.1 hp hr.1 hd] at hA
        have hq : (p.meet r.1).size = n := by rw [Part.size_meet, hp]
        generalize p.meet r.1 = q at hA hq ⊢
        obtain ⟨hp1, hp1ok⟩ := pruneB_sim hq ru hru
        simp only [pr1S] at hA
        cases he : pruneB (lowW n) (codeQ n q) ru with
        | none => rw [he] at hp1; rw [← hp1]; rfl
        | some e =>
        rw [he] at hp1 hA; rw [← hp1]
        simp only [Option.map_some]
        obtain ⟨a1n, a1st, a1ok⟩ := sortB_sim hq rs hrs
        obtain ⟨a3n, a3st, a3ok⟩ := sortB_sim hq rt hrt.tail
        simp only [leaf1B] at hA
        rw [a1n, a3n] at hA
        generalize (sortDrules q (rs.map Prod.fst)).nbForced + nt -
          (sortDrules q (rt.map Prod.fst)).nbForced = k at hA ⊢
        cases k with
        | zero => exact hred q hq hA
        | succ nt' =>
          have := ih q _ _ e nt' hq a3ok a1ok (hp1ok e he) hA
          rw [a1st, a3st] at this
          exact this

/-- `checkDbound2` once the sorts are made. -/
def fast1c (K : Kc) (redc : Part → ℕ → Bool) (p : Part) (pc : ℕ) (b : ℤ) (a1 a3 : SR) : Bool :=
  match (a1.n : ℤ) - (a3.n : ℤ) + b with
  | .ofNat nt => chk1Rec K redc (lenB a3.st + 2) p pc a3.st a1.st [] nt
  | .negSucc _ => false

/-- `checkDbound2` once the code of the part is made. -/
def fast1b (K : Kc) (redc : Part → ℕ → Bool) (tgt src : List Rule) (p : Part) (pc : ℕ) (b : ℤ) : Bool :=
  fast1c K redc p pc b (sortB K.lw pc src) (sortB K.lw pc tgt)

/-- The packed `checkDbound2`. -/
def fast1 (n : ℕ) (K : Kc) (redc : Part → ℕ → Bool) (tgt src : List Rule) (p : Part) (b : ℤ) : Bool :=
  cond (Nat.beq p.size n) (fast1b K redc tgt src p (codeQ n p) b) false

theorem fast1_sound {conv : Part → PRange × Part} {n : ℕ} (rf : DruleFork conv n) (K : Kc)
    (hK : K.Ok n) (redc : Part → ℕ → Bool) (redp : Part → Bool)
    (hred : ∀ q, q.size = n → redc q (codeQ n q) = true → redp q = true)
    (tgt src : List Rule) (ht : tgt.map Prod.fst = rf.target)
    (hs : src.map Prod.fst = rf.source) (htok : RulesOk n tgt) (hsok : RulesOk n src)
    (p : Part) (b : ℤ) (h : fast1 n K redc tgt src p b = true) :
    checkDbound2 redp rf p b = true := by
  simp only [fast1] at h
  cases hc : Nat.beq p.size n with
  | false => rw [hc] at h; exact absurd h (by simp)
  | true =>
  rw [hc, Bool.cond_true] at h
  rw [Nat.beq_eq] at hc
  have hK' := hK
  obtain ⟨lw, kw, rw⟩ := K
  obtain ⟨h1, h2, h3⟩ := hK'
  simp only at h1 h2 h3
  subst h1 h2 h3
  obtain ⟨a1n, a1st, a1ok⟩ := sortB_sim hc src hsok
  obtain ⟨a3n, a3st, a3ok⟩ := sortB_sim hc tgt htok
  simp only [fast1b, fast1c, lenB_eq] at h
  rw [a1n, a3n, hs, ht] at h
  rw [hs] at a1st
  rw [ht] at a3st
  rw [checkDbound2]
  generalize ((sortDrules p rf.source).nbForced : ℤ) - ((sortDrules p rf.target).nbForced : ℤ) + b = z at h ⊢
  cases z with
  | negSucc _ => exact absurd h (by simp)
  | ofNat nt =>
    have := chk1Rec_sound n _ hK redc redp hred _ p _ _ [] nt hc a3ok a1ok (RulesOk.nil n) h
    have e3 : (sortB (lowW n) (codeQ n p) tgt).st.length = (sortDrules p rf.target).straddling.length := by
      rw [← a3st, List.length_map]
    rw [e3, a1st, a3st] at this
    exact this

/-- `RulesOk` as a computation. -/
def rulesOkB (n : ℕ) (l : List Rule) : Bool :=
  l.all fun r => Nat.ble r.1.size n && Nat.beq r.2.1 (codeC n r.1) && Nat.beq r.2.2 (codeM n r.1)

theorem rulesOk_of (n : ℕ) (l : List Rule) (h : rulesOkB n l = true) : RulesOk n l := by
  intro r hr
  have := List.all_eq_true.1 h r hr
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

end FourColor.FastHub

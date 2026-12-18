import FourColorGeometry.Sym.Step

/-!
# Certificate soundness, bit-row version (fast in the kernel)

Same statement as `Step.lean`, but a relation on the states of `G` is a list of rows `(i, mask)`: bit `j` of
`mask` set means the pair `(i, j)`. The automaton `G` is three such relations, one per color. Composition and
containment become a few accelerated `Nat` operations per row.
-/

namespace FourColor.Sym.Fast

open FourColor Color FourColor.Sym

abbrev BRel := List (ℕ × ℕ)
abbrev BStore := List (ℕ × ℕ × BRel)
abbrev GA := Color → BRel

/-- the pair `(i, j)` is in the relation -/
def Mem (R : BRel) (i j : ℕ) : Prop := ∃ e ∈ R, e.1 = i ∧ e.2.testBit j = true

theorem mem_append {A B : BRel} {i j : ℕ} : Mem (A ++ B) i j ↔ Mem A i j ∨ Mem B i j := by
  unfold Mem
  constructor
  · rintro ⟨e, he, h⟩
    rcases List.mem_append.1 he with he | he
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩
  · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
    · exact ⟨e, List.mem_append.2 (Or.inl he), h⟩
    · exact ⟨e, List.mem_append.2 (Or.inr he), h⟩

/-- `G` reads `et` from `p` to `q` -/
def RunG (G : GA) : ℕ → List Color → ℕ → Prop
  | p, [], q => p = q
  | p, c :: et, q => ∃ m, Mem (G c) p m ∧ RunG G m et q

theorem runG_append {G : GA} : ∀ (a b : List Color) (p r : ℕ),
    RunG G p (a ++ b) r ↔ ∃ q, RunG G p a q ∧ RunG G q b r
  | [], b, p, r => by simp [RunG]
  | c :: a, b, p, r => by
    simp only [List.cons_append, RunG, runG_append a b]
    constructor
    · rintro ⟨m, hm, q, h1, h2⟩; exact ⟨q, ⟨m, hm, h1⟩, h2⟩
    · rintro ⟨q, ⟨m, hm, h1⟩, h2⟩; exact ⟨m, hm, q, h1, h2⟩

theorem runG_single {G : GA} {p r : ℕ} {c : Color} : RunG G p [c] r ↔ Mem (G c) p r := by
  simp [RunG]

def Sem (G : GA) (w : Chromogram) (i j : ℕ) : Prop := ∃ et, MS et w ∧ RunG G i et j

theorem Sem.append {G : GA} {w1 w2 : Chromogram} {i k j : ℕ} (h1 : Sem G w1 i k) (h2 : Sem G w2 k j) :
    Sem G (w1 ++ w2) i j := by
  obtain ⟨e1, m1, r1⟩ := h1; obtain ⟨e2, m2, r2⟩ := h2
  exact ⟨e1 ++ e2, m1.append m2, (runG_append _ _ _ _).2 ⟨k, r1, r2⟩⟩

/-- union of the rows of `B` selected by the bits of `m` -/
def orRows (m : ℕ) : BRel → ℕ
  | [] => 0
  | b :: B => if m.testBit b.1 = true then b.2 ||| orRows m B else orRows m B

theorem testBit_orRows {m j : ℕ} : ∀ {B : BRel},
    (orRows m B).testBit j = true ↔ ∃ b ∈ B, m.testBit b.1 = true ∧ b.2.testBit j = true
  | [] => by simp [orRows]
  | b :: B => by
    unfold orRows
    split
    · rename_i h
      rw [Nat.testBit_or, Bool.or_eq_true, testBit_orRows (B := B)]
      constructor
      · rintro (h1 | ⟨b', hb', h1⟩)
        · exact ⟨b, List.mem_cons_self, h, h1⟩
        · exact ⟨b', List.mem_cons_of_mem _ hb', h1⟩
      · rintro ⟨b', hb', h1⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact Or.inl h1.2
        · exact Or.inr ⟨b', hb', h1⟩
    · rename_i h
      rw [testBit_orRows (B := B)]
      constructor
      · rintro ⟨b', hb', h1⟩; exact ⟨b', List.mem_cons_of_mem _ hb', h1⟩
      · rintro ⟨b', hb', h1⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact absurd h1.1 h
        · exact ⟨b', hb', h1⟩

/-- relation composition; empty rows are dropped -/
def comp (A B : BRel) : BRel :=
  A.filterMap fun a => if orRows a.2 B = 0 then none else some (a.1, orRows a.2 B)

theorem mem_comp {A B : BRel} {i j : ℕ} : Mem (comp A B) i j ↔ ∃ k, Mem A i k ∧ Mem B k j := by
  unfold comp Mem
  constructor
  · rintro ⟨e, he, rfl, hj⟩
    obtain ⟨a, ha, h⟩ := List.mem_filterMap.1 he
    by_cases h0 : orRows a.2 B = 0
    · simp [h0] at h
    · simp only [h0, ite_false, Option.some.injEq] at h
      subst h
      obtain ⟨b, hb, h1, h2⟩ := testBit_orRows.1 hj
      exact ⟨b.1, ⟨a, ha, rfl, h1⟩, ⟨b, hb, rfl, h2⟩⟩
  · rintro ⟨k, ⟨a, ha, rfl, h1⟩, ⟨b, hb, rfl, h2⟩⟩
    have hj : (orRows a.2 B).testBit j = true := testBit_orRows.2 ⟨b, hb, h1, h2⟩
    have h0 : orRows a.2 B ≠ 0 := by
      intro h; rw [h] at hj; simp at hj
    exact ⟨(a.1, orRows a.2 B), List.mem_filterMap.2 ⟨a, ha, by simp [h0]⟩, rfl, hj⟩

/-- union of all rows of `R` with index `i` -/
def rowOf (i : ℕ) : BRel → ℕ
  | [] => 0
  | b :: R => if b.1 = i then b.2 ||| rowOf i R else rowOf i R

theorem testBit_rowOf {i j : ℕ} : ∀ {R : BRel}, (rowOf i R).testBit j = true ↔ Mem R i j
  | [] => by simp [rowOf, Mem]
  | b :: R => by
    unfold rowOf
    split
    · rename_i h
      rw [Nat.testBit_or, Bool.or_eq_true, testBit_rowOf (R := R)]
      constructor
      · rintro (h1 | ⟨b', hb', h1⟩)
        · exact ⟨b, List.mem_cons_self, h, h1⟩
        · exact ⟨b', List.mem_cons_of_mem _ hb', h1⟩
      · rintro ⟨b', hb', h1⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact Or.inl h1.2
        · exact Or.inr ⟨b', hb', h1⟩
    · rename_i h
      rw [testBit_rowOf (R := R)]
      constructor
      · rintro ⟨b', hb', h1⟩; exact ⟨b', List.mem_cons_of_mem _ hb', h1⟩
      · rintro ⟨b', hb', h1⟩
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact absurd h1.1 h
        · exact ⟨b', hb', h1⟩

/-- containment test: every row of `σ` lies inside the matching row of `R` -/
def subB (σ R : BRel) : Bool := σ.all fun a => Nat.beq (a.2 ||| rowOf a.1 R) (rowOf a.1 R)

theorem subB_sound {σ R : BRel} (h : subB σ R = true) {i j : ℕ} (hm : Mem σ i j) : Mem R i j := by
  obtain ⟨a, ha, rfl, hb⟩ := hm
  have h1 := Nat.eq_of_beq_eq_true (List.all_eq_true.1 h a ha)
  rw [← testBit_rowOf, ← h1, Nat.testBit_or, hb]; rfl

def br (G : GA) (x y : Color) : Option BRel → BRel
  | none => comp (G x) (G y) ++ comp (G (oth x)) (G (oth y))
  | some R => comp (comp (G x) R) (G y) ++ comp (comp (G (oth x)) R) (G (oth y))

def domB (L : BStore) (p q : ℕ) (R : BRel) : Bool :=
  L.any fun e => Nat.beq e.1 p && (Nat.beq e.2.1 q && subB e.2.2 R)

theorem domB_iff {L : BStore} {p q : ℕ} {R : BRel} :
    domB L p q R = true ↔ ∃ e ∈ L, e.1 = p ∧ e.2.1 = q ∧ subB e.2.2 R = true := by
  unfold domB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨e, he, h⟩
    simp only [Bool.and_eq_true] at h
    exact ⟨e, he, Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, h.2.2⟩
  · rintro ⟨e, he, rfl, rfl, h⟩
    exact ⟨e, he, by simp [Nat.beq_refl, h]⟩

def ckA (W : Edges) (G : GA) (atm : BStore) : Bool :=
  W.all fun e => !isC1 e.2.1 || domB atm e.1 e.2.2 (G c1)

def ckE (W : Edges) (G : GA) (atm : BStore) (e : ℕ × Color × ℕ) : Bool :=
  W.all fun f => !(Nat.beq e.2.2 f.1) || isC1 e.2.1 || isC1 f.2.1 || domB atm e.1 f.2.2 (br G e.2.1 f.2.1 none)

def ckB (W : Edges) (G : GA) (atm : BStore) (s : ℕ × ℕ × BRel) : Bool :=
  W.all fun e => !(Nat.beq e.2.2 s.1) || isC1 e.2.1 || W.all fun f => !(Nat.beq s.2.1 f.1) || isC1 f.2.1 ||
    domB atm e.1 f.2.2 (br G e.2.1 f.2.1 (some s.2.2))

def ckD (cl : BStore) (a : ℕ × ℕ × BRel) : Bool := domB cl a.1 a.2.1 a.2.2

def ckC (cl atm : BStore) (s : ℕ × ℕ × BRel) : Bool :=
  atm.all fun a => !(Nat.beq s.2.1 a.1) || domB cl s.1 a.2.1 (comp s.2.2 a.2.2)

def ckF (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (s : ℕ × ℕ × BRel) : Bool :=
  !(Ws.any fun p => Nat.beq p s.1) || !(Nat.beq s.2.1 Wf) ||
    s.2.2.any fun a => (Gs.any fun i => Nat.beq i a.1) && a.2.testBit Gf

/-- The closure conditions, as separately checkable Bool pieces. -/
structure Check (W : Edges) (G : GA) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (cl atm : BStore) : Prop where
  h0 : (Ws.all fun p => !(Nat.beq p Wf)) = true
  h1 : ckA W G atm = true
  h2 : W.all (ckE W G atm) = true
  h3 : cl.all (ckB W G atm) = true
  h4 : atm.all (ckD cl) = true
  h5 : cl.all (ckC cl atm) = true
  h6 : cl.all (ckF Ws Wf Gs Gf) = true

def Good (G : GA) (L : BStore) (p q : ℕ) (w : Chromogram) : Prop :=
  ∃ σ, (p, q, σ) ∈ L ∧ ∀ i j, Mem σ i j → Sem G w i j

theorem good_of_dom {G : GA} {L : BStore} {p q : ℕ} {R : BRel} {w : Chromogram} (h : domB L p q R = true)
    (hR : ∀ i j, Mem R i j → Sem G w i j) : Good G L p q w := by
  obtain ⟨⟨p', q', σ⟩, hm, rfl, rfl, hs⟩ := domB_iff.1 h
  exact ⟨σ, hm, fun i j hij => hR i j (subB_sound hs hij)⟩

theorem sem_wrap {G : GA} {x y : Color} {t : GramSymbol} {w1 : Chromogram} {i k l j : ℕ}
    (hx : Brk x) (hy : Brk y) (hp : PopOK t x y) (h1 : Mem (G x) i k) (h2 : Sem G w1 k l)
    (h3 : Mem (G y) l j) : Sem G (.push :: w1 ++ [t]) i j := by
  obtain ⟨e1, ms, r⟩ := h2
  refine ⟨x :: e1 ++ [y], ?_, ?_⟩
  · simpa using MS.pair MS.nil ms hx hy hp
  · exact ⟨k, h1, (runG_append _ _ _ _).2 ⟨l, r, runG_single.2 h3⟩⟩

theorem sem_br {G : GA} {x y : Color} {t : GramSymbol} {w1 : Chromogram} (hx : Brk x) (hy : Brk y)
    (hp : PopOK t x y) :
    ∀ (R : Option BRel), (match R with
        | none => w1 = []
        | some R => ∀ i j, Mem R i j → Sem G w1 i j) →
      ∀ i j, Mem (br G x y R) i j → Sem G (.push :: w1 ++ [t]) i j := by
  have hx' := brk_oth hx; have hy' := brk_oth hy; have hp' := popOK_oth hx hy hp
  rintro (_ | R) hR i j hij
  · have hR : w1 = [] := hR
    subst hR
    have s0 : ∀ a, Sem G [] a a := fun a => ⟨[], MS.nil, rfl⟩
    simp only [br, mem_append, mem_comp] at hij
    rcases hij with ⟨k, h1, h3⟩ | ⟨k, h1, h3⟩
    · exact sem_wrap hx hy hp h1 (s0 k) h3
    · exact sem_wrap hx' hy' hp' h1 (s0 k) h3
  · have hR : ∀ i j, Mem R i j → Sem G w1 i j := hR
    simp only [br, mem_append, mem_comp] at hij
    rcases hij with ⟨l, ⟨k, h1, h2⟩, h3⟩ | ⟨l, ⟨k, h1, h2⟩, h3⟩
    · exact sem_wrap hx hy hp h1 (hR _ _ h2) h3
    · exact sem_wrap hx' hy' hp' h1 (hR _ _ h2) h3

section
variable {W : Edges} {G : GA} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ} {cl atm : BStore}

theorem good_step (h : Check W G Ws Wf Gs Gf cl atm) {p m q : ℕ} {w wa : Chromogram}
    (h1 : (p = m ∧ w = []) ∨ Good G cl p m w) (h2 : Good G atm m q wa) : Good G cl p q (w ++ wa) := by
  obtain ⟨a, ha, has⟩ := h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨R, hR, hRs⟩
  · exact good_of_dom (List.all_eq_true.1 h.h4 _ ha) (by simpa using has)
  · have k := List.all_eq_true.1 (List.all_eq_true.1 h.h5 _ hR) _ ha
    have k : domB cl p q (comp R a) = true := by
      simpa [Nat.beq_refl] using k
    refine good_of_dom k ?_
    intro i j hij
    obtain ⟨k, hk1, hk2⟩ := mem_comp.1 hij
    exact (hRs _ _ hk1).append (has _ _ hk2)

theorem sound (h : Check W G Ws Wf Gs Gf cl atm) {et : List Color} {w : Chromogram} (hm : MS et w) :
    ∀ p q, et ≠ [] → Run W p et q → Good G cl p q w := by
  induction hm with
  | nil => intro p q hne; exact absurd rfl hne
  | @skip et w hm ih =>
    intro p q _ hr
    obtain ⟨m, hr1, hr2⟩ := (run_append _ _ _ _).1 hr
    have hr2 := run_single.1 hr2
    have hat : Good G atm m q [.skip] := by
      have k := List.all_eq_true.1 h.h1 _ hr2
      have k : domB atm m q (G c1) = true := by simpa [isC1] using k
      refine good_of_dom k ?_
      intro i j hij
      exact ⟨[c1], by simpa using MS.skip MS.nil, runG_single.2 hij⟩
    refine good_step h ?_ hat
    by_cases he : et = []
    · subst he; exact Or.inl ⟨hr1, hm.nil_of_nil rfl⟩
    · exact Or.inr (ih p m he hr1)
  | @pair et w et1 w1 x y t hm hm1 hx hy hp ih ih1 =>
    intro p q _ hr
    have hr : Run W p (et ++ ([x] ++ (et1 ++ [y]))) q := by simpa using hr
    obtain ⟨m, hr1, hr⟩ := (run_append _ _ _ _).1 hr
    obtain ⟨m1, hrx, hr⟩ := (run_append _ _ _ _).1 hr
    obtain ⟨m2, hr2, hry⟩ := (run_append _ _ _ _).1 hr
    have hrx := run_single.1 hrx
    have hry := run_single.1 hry
    have hx1 : isC1 x = false := by rcases hx with rfl | rfl <;> rfl
    have hy1 : isC1 y = false := by rcases hy with rfl | rfl <;> rfl
    have hat : Good G atm m q (.push :: w1 ++ [t]) := by
      by_cases he : et1 = []
      · subst he
        have hw1 := hm1.nil_of_nil rfl
        have hmm : m1 = m2 := hr2
        subst hmm
        have k := List.all_eq_true.1 (List.all_eq_true.1 h.h2 _ hrx) _ hry
        have k : domB atm m q (br G x y none) = true := by simpa [Nat.beq_refl, hx1, hy1] using k
        exact good_of_dom k (sem_br hx hy hp none hw1)
      · obtain ⟨R, hR, hRs⟩ := ih1 m1 m2 he hr2
        have k := List.all_eq_true.1 (List.all_eq_true.1 h.h3 _ hR) _ hrx
        dsimp only at k
        simp only [Nat.beq_refl, hx1, Bool.not_true, Bool.false_or, Bool.or_false] at k
        have k := List.all_eq_true.1 k _ hry
        dsimp only at k
        simp only [Nat.beq_refl, hy1, Bool.not_true, Bool.false_or, Bool.or_false] at k
        exact good_of_dom k (sem_br hx hy hp (some R) hRs)
    have key : Good G cl p q (w ++ (.push :: w1 ++ [t])) := by
      refine good_step h ?_ hat
      by_cases he : et = []
      · subst he; exact Or.inl ⟨hr1, hm.nil_of_nil rfl⟩
      · exact Or.inr (ih p m he hr1)
    simpa using key

/-- **Certificate soundness (bit-row version).** -/
theorem cert_sound (h : Check W G Ws Wf Gs Gf cl atm) {et : List Color} {p : ℕ} (hp : p ∈ Ws)
    (hr : Run W p et Wf) {w : Chromogram} (hm : matchg [] et w) :
    ∃ et', matchg [] et' w ∧ ∃ i ∈ Gs, RunG G i et' Gf := by
  have hne : et ≠ [] := by
    rintro rfl
    have e : p = Wf := hr
    have k := List.all_eq_true.1 h.h0 p hp
    rw [e, Nat.beq_refl] at k; exact absurd k (by decide)
  obtain ⟨σ, hσ, hs⟩ := sound h ((matchg_iff_MS et w).1 hm) p Wf hne hr
  have k := List.all_eq_true.1 h.h6 _ hσ
  unfold ckF at k
  have hp' : (Ws.any fun q => Nat.beq q p) = true := List.any_eq_true.2 ⟨p, hp, Nat.beq_refl p⟩
  simp only [hp', Nat.beq_refl, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true] at k
  obtain ⟨a, ha, ⟨i, hi, hia⟩, hf⟩ := k
  have hia := Nat.eq_of_beq_eq_true hia
  obtain ⟨et', ms, r⟩ := hs a.1 Gf ⟨a, ha, rfl, hf⟩
  exact ⟨et', (matchg_iff_MS et' w).2 ms, a.1, hia ▸ hi, r⟩

end

end FourColor.Sym.Fast

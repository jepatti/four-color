import FourColorGeometry.Sym.Bal

/-!
# Certificate soundness for the symbolic Kempe step

`W` and `G` are automata reading edge traces (lists of colors). A certificate is two finite stores of
"summaries" `(p, q, σ)`: `p, q` states of `W`, `σ` a relation on states of `G`. `Check` is a decidable
closure condition on the stores. `cert_sound`: if `Check` holds then for every trace `et` accepted by `W` and
every chromogram `w` matching it, some trace `et'` accepted by `G` matches `w` as well. That is exactly the
hypothesis shape of the port's `kempeCoclosure_of_rank` (one Kempe step from the family `W` into `G`),
for every length at once.
-/

namespace FourColor.Sym

open FourColor Color

abbrev Edges := List (ℕ × Color × ℕ)
abbrev Rel := List (ℕ × ℕ)
abbrev Store := List (ℕ × ℕ × Rel)

/-- `Run E p et q`: the automaton with edge list `E` reads `et` from state `p` to state `q`. -/
def Run (E : Edges) : ℕ → List Color → ℕ → Prop
  | p, [], q => p = q
  | p, c :: et, q => ∃ m, (p, c, m) ∈ E ∧ Run E m et q

theorem run_append {E : Edges} : ∀ (a b : List Color) (p r : ℕ),
    Run E p (a ++ b) r ↔ ∃ q, Run E p a q ∧ Run E q b r
  | [], b, p, r => by simp [Run]
  | c :: a, b, p, r => by
    simp only [List.cons_append, Run, run_append a b]
    constructor
    · rintro ⟨m, hm, q, h1, h2⟩; exact ⟨q, ⟨m, hm, h1⟩, h2⟩
    · rintro ⟨q, ⟨m, hm, h1⟩, h2⟩; exact ⟨m, hm, q, h1, h2⟩

theorem run_single {E : Edges} {p r : ℕ} {c : Color} : Run E p [c] r ↔ (p, c, r) ∈ E := by
  simp [Run]

/-- the relation a chromogram induces on `G`: some trace matching it runs from `i` to `j` -/
def Sem (G : Edges) (w : Chromogram) (i j : ℕ) : Prop := ∃ et, MS et w ∧ Run G i et j

theorem Sem.append {G : Edges} {w1 w2 : Chromogram} {i k j : ℕ} (h1 : Sem G w1 i k) (h2 : Sem G w2 k j) :
    Sem G (w1 ++ w2) i j := by
  obtain ⟨e1, m1, r1⟩ := h1; obtain ⟨e2, m2, r2⟩ := h2
  exact ⟨e1 ++ e2, m1.append m2, (run_append _ _ _ _).2 ⟨k, r1, r2⟩⟩

/-- one-letter relation of `G` -/
def Dc (G : Edges) (c : Color) : Rel := G.filterMap fun e => if e.2.1 = c then some (e.1, e.2.2) else none

theorem mem_Dc {G : Edges} {c : Color} {i j : ℕ} : (i, j) ∈ Dc G c ↔ (i, c, j) ∈ G := by
  unfold Dc
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, c', b⟩, hm, h⟩
    by_cases hc : c' = c
    · subst hc; simp at h; obtain ⟨rfl, rfl⟩ := h; exact hm
    · simp [hc] at h
  · intro h; exact ⟨(i, c, j), h, by simp⟩

/-- relation composition -/
def comp (A B : Rel) : Rel :=
  A.flatMap fun a => B.filterMap fun b => if a.2 = b.1 then some (a.1, b.2) else none

theorem mem_comp {A B : Rel} {i j : ℕ} : (i, j) ∈ comp A B ↔ ∃ k, (i, k) ∈ A ∧ (k, j) ∈ B := by
  unfold comp
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨a1, a2⟩, ha, h⟩
    rw [List.mem_filterMap] at h
    obtain ⟨⟨b1, b2⟩, hb, h⟩ := h
    by_cases hc : a2 = b1
    · subst hc; simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨a2, ha, hb⟩
    · simp [hc] at h
  · rintro ⟨k, ha, hb⟩
    exact ⟨(i, k), ha, List.mem_filterMap.2 ⟨(k, j), hb, by simp⟩⟩

/-- the other bracket color -/
def oth : Color → Color
  | c2 => c3
  | c3 => c2
  | c => c

theorem brk_oth {x : Color} (h : Brk x) : Brk (oth x) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem popOK_oth {t : GramSymbol} {x y : Color} (hx : Brk x) (hy : Brk y) (h : PopOK t x y) :
    PopOK t (oth x) (oth y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, by decide⟩
      | exact absurd rfl h
      | exact absurd h (by decide)

/-- relation of a bracket pair `x … y` around `R` (or around nothing) -/
def br (G : Edges) (x y : Color) : Option Rel → Rel
  | none => comp (Dc G x) (Dc G y) ++ comp (Dc G (oth x)) (Dc G (oth y))
  | some R => comp (comp (Dc G x) R) (Dc G y) ++ comp (comp (Dc G (oth x)) R) (Dc G (oth y))

/-- some stored summary at `(p, q)` is contained in `R` -/
def Dom (L : Store) (p q : ℕ) (R : Rel) : Prop :=
  ∃ e ∈ L, e.1 = p ∧ e.2.1 = q ∧ ∀ ij ∈ e.2.2, ij ∈ R

instance (L : Store) (p q : ℕ) (R : Rel) : Decidable (Dom L p q R) := by unfold Dom; infer_instance

/-- The closure conditions a certificate `(cl, atm)` must satisfy. -/
def Check (W G : Edges) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (cl atm : Store) : Prop :=
  Wf ∉ Ws ∧
  (∀ e ∈ W, e.2.1 = c1 → Dom atm e.1 e.2.2 (Dc G c1)) ∧
  (∀ e ∈ W, ∀ f ∈ W, e.2.2 = f.1 → e.2.1 ≠ c1 → f.2.1 ≠ c1 →
    Dom atm e.1 f.2.2 (br G e.2.1 f.2.1 none)) ∧
  (∀ s ∈ cl, ∀ e ∈ W, e.2.2 = s.1 → e.2.1 ≠ c1 → ∀ f ∈ W, s.2.1 = f.1 → f.2.1 ≠ c1 →
    Dom atm e.1 f.2.2 (br G e.2.1 f.2.1 (some s.2.2))) ∧
  (∀ a ∈ atm, Dom cl a.1 a.2.1 a.2.2) ∧
  (∀ s ∈ cl, ∀ a ∈ atm, s.2.1 = a.1 → Dom cl s.1 a.2.1 (comp s.2.2 a.2.2)) ∧
  (∀ s ∈ cl, s.1 ∈ Ws → s.2.1 = Wf → ∃ ij ∈ s.2.2, ij.1 ∈ Gs ∧ ij.2 = Gf)

instance (W G : Edges) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (cl atm : Store) :
    Decidable (Check W G Ws Wf Gs Gf cl atm) := by unfold Check; infer_instance

/-- a stored summary at `(p, q)` all of whose pairs are realised by `w` -/
def Good (G : Edges) (L : Store) (p q : ℕ) (w : Chromogram) : Prop :=
  ∃ σ, (p, q, σ) ∈ L ∧ ∀ ij ∈ σ, Sem G w ij.1 ij.2

theorem good_of_dom {G : Edges} {L : Store} {p q : ℕ} {R : Rel} {w : Chromogram} (h : Dom L p q R)
    (hR : ∀ ij ∈ R, Sem G w ij.1 ij.2) : Good G L p q w := by
  obtain ⟨⟨p', q', σ⟩, hm, rfl, rfl, hs⟩ := h
  exact ⟨σ, hm, fun ij hij => hR ij (hs ij hij)⟩

theorem MS.nil_of_nil {et : List Color} {w : Chromogram} (h : MS et w) (he : et = []) : w = [] := by
  cases h with
  | nil => rfl
  | skip _ => simp at he
  | pair _ _ _ _ _ => simp at he

theorem sem_wrap {G : Edges} {x y : Color} {t : GramSymbol} {w1 : Chromogram} {i k l j : ℕ}
    (hx : Brk x) (hy : Brk y) (hp : PopOK t x y) (h1 : (i, x, k) ∈ G) (h2 : Sem G w1 k l)
    (h3 : (l, y, j) ∈ G) : Sem G (.push :: w1 ++ [t]) i j := by
  obtain ⟨e1, ms, r⟩ := h2
  refine ⟨x :: e1 ++ [y], ?_, ?_⟩
  · simpa using MS.pair MS.nil ms hx hy hp
  · exact ⟨k, h1, (run_append _ _ _ _).2 ⟨l, r, run_single.2 h3⟩⟩

theorem sem_br {G : Edges} {x y : Color} {t : GramSymbol} {w1 : Chromogram} (hx : Brk x) (hy : Brk y)
    (hp : PopOK t x y) :
    ∀ (R : Option Rel), (match R with
        | none => w1 = []
        | some R => ∀ ij ∈ R, Sem G w1 ij.1 ij.2) →
      ∀ ij ∈ br G x y R, Sem G (.push :: w1 ++ [t]) ij.1 ij.2 := by
  have hx' := brk_oth hx; have hy' := brk_oth hy; have hp' := popOK_oth hx hy hp
  rintro (_ | R) hR ⟨i, j⟩ hij
  · have hR : w1 = [] := hR
    subst hR
    have s0 : ∀ a, Sem G [] a a := fun a => ⟨[], MS.nil, rfl⟩
    simp only [br, List.mem_append, mem_comp, mem_Dc] at hij
    rcases hij with ⟨k, h1, h3⟩ | ⟨k, h1, h3⟩
    · exact sem_wrap hx hy hp h1 (s0 k) h3
    · exact sem_wrap hx' hy' hp' h1 (s0 k) h3
  · have hR : ∀ ij ∈ R, Sem G w1 ij.1 ij.2 := hR
    simp only [br, List.mem_append, mem_comp, mem_Dc] at hij
    rcases hij with ⟨l, ⟨k, h1, h2⟩, h3⟩ | ⟨l, ⟨k, h1, h2⟩, h3⟩
    · exact sem_wrap hx hy hp h1 (hR _ h2) h3
    · exact sem_wrap hx' hy' hp' h1 (hR _ h2) h3

section
variable {W G : Edges} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ} {cl atm : Store}

/-- closed stretch (or nothing) followed by one atom is a closed stretch -/
theorem good_step (h : Check W G Ws Wf Gs Gf cl atm) {p m q : ℕ} {w wa : Chromogram}
    (h1 : (p = m ∧ w = []) ∨ Good G cl p m w) (h2 : Good G atm m q wa) : Good G cl p q (w ++ wa) := by
  obtain ⟨-, -, -, -, k3, k4, -⟩ := h
  obtain ⟨a, ha, has⟩ := h2
  rcases h1 with ⟨rfl, rfl⟩ | ⟨R, hR, hRs⟩
  · exact good_of_dom (k3 _ ha) (by simpa using has)
  · refine good_of_dom (k4 _ hR _ ha rfl) ?_
    rintro ⟨i, j⟩ hij
    obtain ⟨k, hk1, hk2⟩ := mem_comp.1 hij
    exact (hRs _ hk1).append (has _ hk2)

/-- Every nonempty stretch read by `W` and matched by `w` has a stored summary realised by `w`. -/
theorem sound (h : Check W G Ws Wf Gs Gf cl atm) {et : List Color} {w : Chromogram} (hm : MS et w) :
    ∀ p q, et ≠ [] → Run W p et q → Good G cl p q w := by
  have hh := h
  obtain ⟨-, k1, k2e, k2, -, -, -⟩ := hh
  induction hm with
  | nil => intro p q hne; exact absurd rfl hne
  | @skip et w hm ih =>
    intro p q _ hr
    obtain ⟨m, hr1, hr2⟩ := (run_append _ _ _ _).1 hr
    have hr2 := run_single.1 hr2
    have hat : Good G atm m q [.skip] := by
      refine good_of_dom (k1 _ hr2 rfl) ?_
      rintro ⟨i, j⟩ hij
      exact ⟨[c1], by simpa using MS.skip MS.nil, run_single.2 (mem_Dc.1 hij)⟩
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
    have hx1 : x ≠ c1 := by rcases hx with rfl | rfl <;> decide
    have hy1 : y ≠ c1 := by rcases hy with rfl | rfl <;> decide
    have hat : Good G atm m q (.push :: w1 ++ [t]) := by
      by_cases he : et1 = []
      · subst he
        have hw1 := hm1.nil_of_nil rfl
        have hmm : m1 = m2 := hr2
        subst hmm
        exact good_of_dom (k2e _ hrx _ hry rfl hx1 hy1) (sem_br hx hy hp none hw1)
      · obtain ⟨R, hR, hRs⟩ := ih1 m1 m2 he hr2
        exact good_of_dom (k2 _ hR _ hrx rfl hx1 _ hry rfl hy1) (sem_br hx hy hp (some R) hRs)
    have key : Good G cl p q (w ++ (.push :: w1 ++ [t])) := by
      refine good_step h ?_ hat
      by_cases he : et = []
      · subst he; exact Or.inl ⟨hr1, hm.nil_of_nil rfl⟩
      · exact Or.inr (ih p m he hr1)
    simpa using key

/-- **Certificate soundness.** If `Check` holds, every chromogram matching a trace accepted by `W`
also matches a trace accepted by `G`. -/
theorem cert_sound (h : Check W G Ws Wf Gs Gf cl atm) {et : List Color} {p : ℕ} (hp : p ∈ Ws)
    (hr : Run W p et Wf) {w : Chromogram} (hm : matchg [] et w) :
    ∃ et', matchg [] et' w ∧ ∃ i ∈ Gs, Run G i et' Gf := by
  have hne : et ≠ [] := by
    rintro rfl
    have : p = Wf := hr
    exact h.1 (this ▸ hp)
  obtain ⟨σ, hσ, hs⟩ := sound h ((matchg_iff_MS et w).1 hm) p Wf hne hr
  obtain ⟨⟨i, j⟩, hij, hi, hj⟩ := h.2.2.2.2.2.2 _ hσ hp rfl
  obtain ⟨et', ms, r⟩ := hs _ hij
  have hj : j = Gf := hj
  subst hj
  exact ⟨et', (matchg_iff_MS et' w).2 ms, i, hi, r⟩

end

/-! ## A Bool version of `Check` that the kernel can evaluate -/

def isC1 : Color → Bool
  | c1 => true
  | _ => false

theorem isC1_iff {c : Color} : isC1 c = true ↔ c = c1 := by cases c <;> simp [isC1]

def relSub (σ R : Rel) : Bool := σ.all fun a => R.any fun b => a.1 == b.1 && a.2 == b.2

theorem relSub_iff {σ R : Rel} : relSub σ R = true ↔ ∀ ij ∈ σ, ij ∈ R := by
  unfold relSub
  rw [List.all_eq_true]
  refine forall₂_congr fun a _ => ?_
  rw [List.any_eq_true]
  constructor
  · rintro ⟨b, hb, h⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have : a = b := Prod.ext h.1 h.2
    exact this ▸ hb
  · intro h; exact ⟨a, h, by simp⟩

def domB (L : Store) (p q : ℕ) (R : Rel) : Bool := L.any fun e => e.1 == p && (e.2.1 == q && relSub e.2.2 R)

theorem domB_iff {L : Store} {p q : ℕ} {R : Rel} : domB L p q R = true ↔ Dom L p q R := by
  unfold domB Dom
  rw [List.any_eq_true]
  simp only [Bool.and_eq_true, beq_iff_eq, relSub_iff]

/-- bracket closure for one stored summary -/
def ckB (W G : Edges) (atm : Store) (s : ℕ × ℕ × Rel) : Bool :=
  W.all fun e => !(e.2.2 == s.1) || isC1 e.2.1 || W.all fun f => !(s.2.1 == f.1) || isC1 f.2.1 ||
    domB atm e.1 f.2.2 (br G e.2.1 f.2.1 (some s.2.2))

/-- concatenation closure for one stored summary -/
def ckC (cl atm : Store) (s : ℕ × ℕ × Rel) : Bool :=
  atm.all fun a => !(s.2.1 == a.1) || domB cl s.1 a.2.1 (comp s.2.2 a.2.2)

/-- empty-bracket rule for one edge of `W` -/
def ckE (W G : Edges) (atm : Store) (e : ℕ × Color × ℕ) : Bool :=
  W.all fun f => !(e.2.2 == f.1) || isC1 e.2.1 || isC1 f.2.1 || domB atm e.1 f.2.2 (br G e.2.1 f.2.1 none)

def checkB (W G : Edges) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (cl atm : Store) : Bool :=
  (Ws.all fun p => !(p == Wf)) &&
  (W.all fun e => !isC1 e.2.1 || domB atm e.1 e.2.2 (Dc G c1)) &&
  W.all (ckE W G atm) &&
  cl.all (ckB W G atm) &&
  (atm.all fun a => domB cl a.1 a.2.1 a.2.2) &&
  cl.all (ckC cl atm) &&
  (cl.all fun s => !(Ws.any fun p => p == s.1) || !(s.2.1 == Wf) ||
    s.2.2.any fun ij => (Gs.any fun i => i == ij.1) && ij.2 == Gf)

theorem check_of_checkB {W G : Edges} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ} {cl atm : Store}
    (h : checkB W G Ws Wf Gs Gf cl atm = true) : Check W G Ws Wf Gs Gf cl atm := by
  unfold checkB ckB ckC ckE at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq, domB_iff, Bool.not_eq_true, ← Bool.not_eq_true, isC1_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨fun hc => h0 _ hc rfl, ?_, ?_, ?_, h4, ?_, ?_⟩
  · intro e he hc; rcases h1 e he with h | h
    · exact absurd hc h
    · exact h
  · intro e he f hf h hc hd; rcases h2 e he f hf with ((h' | h') | h') | h'
    · exact absurd h h'
    · exact absurd h' hc
    · exact absurd h' hd
    · exact h'
  · intro s hs e he h hc f hf h' hd; rcases h3 s hs e he with (k | k) | k
    · exact absurd h k
    · exact absurd k hc
    · rcases k f hf with (k | k) | k
      · exact absurd h' k
      · exact absurd k hd
      · exact k
  · intro s hs a ha h; rcases h5 s hs a ha with k | k
    · exact absurd h k
    · exact k
  · intro s hs hp hq; rcases h6 s hs with (k | k) | k
    · exact absurd ⟨s.1, hp, rfl⟩ k
    · exact absurd hq k
    · obtain ⟨ij, hij, ⟨i, hi, rfl⟩, hg⟩ := k
      exact ⟨ij, hij, hi, hg⟩

theorem all_cons {α : Type} {p : α → Bool} {a : α} {l : List α} (h : p a = true) (hl : l.all p = true) :
    (a :: l).all p = true := by simp [h, hl]

theorem all_append {α : Type} {p : α → Bool} {l1 l2 : List α} (h1 : l1.all p = true) (h2 : l2.all p = true) :
    (l1 ++ l2).all p = true := by simp [h1, h2]

/-- assemble `checkB` from separately checked pieces -/
theorem checkB_of_parts {W G : Edges} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ} {cl atm : Store}
    (h0 : (Ws.all fun p => !(p == Wf)) = true)
    (h1 : (W.all fun e => !isC1 e.2.1 || domB atm e.1 e.2.2 (Dc G c1)) = true)
    (h2 : W.all (ckE W G atm) = true)
    (h3 : cl.all (ckB W G atm) = true)
    (h4 : (atm.all fun a => domB cl a.1 a.2.1 a.2.2) = true)
    (h5 : cl.all (ckC cl atm) = true)
    (h6 : (cl.all fun s => !(Ws.any fun p => p == s.1) || !(s.2.1 == Wf) ||
      s.2.2.any fun ij => (Gs.any fun i => i == ij.1) && ij.2 == Gf) = true) :
    checkB W G Ws Wf Gs Gf cl atm = true := by
  unfold checkB; rw [h0, h1, h2, h3, h4, h5, h6]; rfl

end FourColor.Sym

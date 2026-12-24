module

public import Fam.Chains

@[expose] public section

/-!
# Automata that read colorings

An automaton is a list of edges `(state, color, state)` with its first and last states. `Run` and `Acc` say what it reads; `Mem` and `RunG` are the
same for a table of bit rows, which the kernel handles faster. `coloring words` and `traces` (the sums of neighboring colors) are linked by
`WordTr`. The last part is about renaming the colors.
-/

namespace Fam.Sym

open Color

/-- equal colors -/
def ceq : Color → Color → Bool
  | c0, c0 => true
  | c1, c1 => true
  | c2, c2 => true
  | c3, c3 => true
  | _, _ => false

abbrev Edges := List (ℕ × Color × ℕ)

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

/-- the other bracket color -/
def oth : Color → Color
  | c2 => c3
  | c3 => c2
  | c => c

theorem brk_oth {x : Color} (h : Brk x) : Brk (oth x) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem popOK_oth {t : Bool} {x y : Color} (hx : Brk x) (hy : Brk y) (h : PopOK t x y) :
    PopOK t (oth x) (oth y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr ⟨rfl, by decide⟩
      | exact absurd rfl h
      | exact absurd h (by decide)

def isC1 : Color → Bool
  | c1 => true
  | _ => false

abbrev BRel := List (ℕ × ℕ)
abbrev GA := Color → BRel

/-- the pair `(i, j)` is in the relation -/
def Mem (R : BRel) (i j : ℕ) : Prop := ∃ e ∈ R, e.1 = i ∧ e.2.testBit j = true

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

def Sem (G : GA) (w : Shape) (i j : ℕ) : Prop := ∃ et, MS et w ∧ RunG G i et j

theorem Sem.append {G : GA} {w1 w2 : Shape} {i k j : ℕ} (h1 : Sem G w1 i k) (h2 : Sem G w2 k j) :
    Sem G (w1 ++ w2) i j := by
  obtain ⟨e1, m1, r1⟩ := h1; obtain ⟨e2, m2, r2⟩ := h2
  exact ⟨e1 ++ e2, m1.append m2, (runG_append _ _ _ _).2 ⟨k, r1, r2⟩⟩

theorem sem_wrap {G : GA} {x y : Color} {t : Bool} {w1 : Shape} {i k l j : ℕ}
    (hx : Brk x) (hy : Brk y) (hp : PopOK t x y) (h1 : Mem (G x) i k) (h2 : Sem G w1 k l)
    (h3 : Mem (G y) l j) : Sem G (.pair .nil w1 t) i j := by
  obtain ⟨e1, ms, r⟩ := h2
  refine ⟨x :: e1 ++ [y], ?_, ?_⟩
  · simpa using MS.pair MS.nil ms hx hy hp
  · exact ⟨k, h1, (runG_append _ _ _ _).2 ⟨l, r, runG_single.2 h3⟩⟩

/-- a ring-word automaton: edges, start states, accepting states -/
structure VA where
  E : Edges
  st : List ℕ
  acc : List ℕ

def VA.Acc (V : VA) (u : List Color) : Prop := ∃ s ∈ V.st, ∃ f ∈ V.acc, Run V.E s u f

/-- consecutive colors differ, starting from `c` -/
def Chain (c : Color) : List Color → Prop
  | [] => True
  | d :: l => c ≠ d ∧ Chain d l

/-- `tab` lists `(v, c, p)`: after reading a prefix ending in color `c`, `V` in state `v` corresponds to `W` in `p` -/
def FwdOK (V : VA) (W : Edges) (Ws : List ℕ) (Wf : ℕ) (tab : List (ℕ × Color × ℕ)) : Prop :=
  (∀ s ∈ V.st, ∀ e ∈ V.E, e.1 = s → e.2.1 = c0 → ∃ p ∈ Ws, (e.2.2, c0, p) ∈ tab) ∧
  (∀ t ∈ tab, ∀ e ∈ V.E, e.1 = t.1 → e.2.1 ≠ t.2.1 →
    ∃ t2 ∈ tab, t2.1 = e.2.2 ∧ t2.2.1 = e.2.1 ∧ (t.2.2, t.2.1 + e.2.1, t2.2.2) ∈ W) ∧
  (∀ t ∈ tab, t.1 ∈ V.acc → t.2.1 ≠ c0 → (t.2.2, t.2.1, Wf) ∈ W)

theorem fwd_run {V : VA} {W : Edges} {Ws : List ℕ} {Wf : ℕ} {tab : List (ℕ × Color × ℕ)}
    (h : FwdOK V W Ws Wf tab) {f : ℕ} (hf : f ∈ V.acc) :
    ∀ (l : List Color) (c : Color) (v p : ℕ), (v, c, p) ∈ tab → Chain c l → Run V.E v l f →
      l.getLastD c ≠ c0 → Run W p (steps c (l ++ [c0])) Wf
  | [], c, v, p, ht, _, hr, hl => by
    have hv : v = f := hr
    subst hv
    have := h.2.2 _ ht hf hl
    simp only [List.nil_append, steps]
    exact ⟨Wf, by simpa using this, rfl⟩
  | d :: l, c, v, p, ht, hc, hr, hl => by
    obtain ⟨m, hm, hr'⟩ := hr
    obtain ⟨t2, ht2, h1, h2, h3⟩ := h.2.1 _ ht (v, d, m) hm rfl (fun e => hc.1 e.symm)
    obtain ⟨m', d', p2⟩ := t2
    simp only at h1 h2 h3
    subst h1; subst h2
    have hl' : l.getLastD d' ≠ c0 := by
      cases l with
      | nil => simpa using hl
      | cons x l => simpa [List.getLastD] using hl
    have ih := fwd_run h hf l d' m' p2 ht2 hc.2 hr' hl'
    exact ⟨p2, h3, ih⟩

/-- **Words to traces.** A proper word accepted by `V` has its trace accepted by `W`. -/
theorem fwd {V : VA} {W : Edges} {Ws : List ℕ} {Wf : ℕ} {tab : List (ℕ × Color × ℕ)}
    (h : FwdOK V W Ws Wf tab) {l : List Color} (hacc : V.Acc (c0 :: l)) (hc : Chain c0 l)
    (hl : l.getLastD c0 ≠ c0) : ∃ p ∈ Ws, Run W p (trace (c0 :: l)) Wf := by
  obtain ⟨s, hs, f, hf, m, hm, hr⟩ := hacc
  obtain ⟨p, hp, ht⟩ := h.1 s hs (s, c0, m) hm rfl rfl
  refine ⟨p, hp, ?_⟩
  rw [trace_cons]
  exact fwd_run h hf l c0 m p ht hc hr hl

/-! ### Bit-row automaton to edge list -/

/-! ### Bool versions for the kernel -/

theorem nbeq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩

theorem ceq_iff {a b : Color} : ceq a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [ceq]

def edgeB (E : Edges) (a : ℕ) (c : Color) (b : ℕ) : Bool :=
  E.any fun e => Nat.beq e.1 a && (ceq e.2.1 c && Nat.beq e.2.2 b)

theorem edgeB_iff {E : Edges} {a b : ℕ} {c : Color} : edgeB E a c b = true ↔ (a, c, b) ∈ E := by
  unfold edgeB
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a', c', b'⟩, he, h⟩
    simp only [Bool.and_eq_true, nbeq_iff, ceq_iff] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact he
  · intro h; exact ⟨_, h, by simp [ceq_iff.2]⟩

theorem leads_of_rank_perm {P S : List Color → Prop} (rank : List Color → ℕ)
    (hcert : ∀ et, S et → ∃ g : Ren, ∀ w, MS (et.map g) w →
      ∃ et', MS et' w ∧
        (P et' ∨ ∃ g' : Ren, S (et'.map g') ∧ rank (et'.map g') < rank et))
    {et : List Color} (hS : S et) : Leads P et := by
  have key : ∀ n et, rank et = n → S et → Leads P et := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro et hn hSet P1 hP1 hP1et
      obtain ⟨g, hg⟩ := hcert et hSet
      -- the closed predicate also holds the permuted trace, and supplies a bracket word matching it
      have hP1g : P1 (et.map g) := (hP1 et hP1et).1 g
      obtain ⟨-, w, hmw, hwP1⟩ := hP1 (et.map g) hP1g
      obtain ⟨et', hmw', hcase⟩ := hg w hmw
      have hP1et' : P1 et' := hwP1 et' hmw'
      rcases hcase with hPet' | ⟨g', hSg, hlt⟩
      · exact ⟨et', hPet', hP1et'⟩
      · exact ih (rank (et'.map g')) (hn ▸ hlt) _ rfl hSg P1 hP1 ((hP1 et' hP1et').1 g')
  exact key (rank et) et rfl hS

end Fam.Sym

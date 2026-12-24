module

public import Fam.Sym.Words

@[expose] public section

/-!
# The certificate of one Kempe step

`W` reads the traces of a class and `G` the traces where the step may land. A certificate lists summaries: two states of `W` and a
relation on the states of `G`. `Check` is a closure condition on the list; when it holds, every trace of `W` and every bracket word that matches it
have a trace of `G` that matches the bracket word too, for traces of every length at once. The hints in the certificate are not trusted: a wrong one makes a
check fail.
-/

namespace Fam.Sym

open Color

/-- bit mask of a column list -/
def mk : List ℕ → ℕ
  | [] => 0
  | c :: cs => (1 <<< c) ||| mk cs

theorem testBit_mk {j : ℕ} : ∀ {cs : List ℕ}, (mk cs).testBit j = true ↔ j ∈ cs
  | [] => by simp [mk]
  | c :: cs => by
    simp only [mk, Nat.testBit_or, Bool.or_eq_true, testBit_mk (cs := cs), List.mem_cons, Nat.one_shiftLeft,
      Nat.testBit_two_pow]
    constructor
    · rintro (h | h)
      · exact Or.inl (by simpa [eq_comm] using h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (by simp [h])
      · exact Or.inr h

/-- a relation: search tree over row indices, leaves are rows `(i, columns)` -/
inductive ST
  | nil : ST
  | leaf : ℕ → List ℕ → ST
  | node : ℕ → ST → ST → ST

/-- all rows, left to right -/
def ST.rows : ST → List (ℕ × List ℕ)
  | .nil => []
  | .leaf i cs => [(i, cs)]
  | .node _ l r => l.rows ++ r.rows

/-- a test of every row, by walking the tree (much cheaper for the kernel than `rows`) -/
def ST.all (f : ℕ → List ℕ → Bool) : ST → Bool
  | .nil => true
  | .leaf i cs => f i cs
  | .node _ l r => l.all f && r.all f

theorem ST.all_rows {f : ℕ → List ℕ → Bool} : ∀ {t : ST}, t.all f = true → ∀ a ∈ t.rows, f a.1 a.2 = true
  | .nil, _, a, ha => by simp [ST.rows] at ha
  | .leaf i cs, h, a, ha => by
    simp only [ST.rows, List.mem_singleton] at ha
    subst ha; exact h
  | .node p l r, h, a, ha => by
    simp only [ST.all, Bool.and_eq_true] at h
    simp only [ST.rows, List.mem_append] at ha
    exact ha.elim (ST.all_rows h.1 a) (ST.all_rows h.2 a)

/-- the relation as bit rows -/
def ST.br (t : ST) : BRel := t.rows.map fun a => (a.1, mk a.2)

/-- columns of row `k` (empty if the search misses) -/
def ST.cols : ST → ℕ → List ℕ
  | .nil, _ => []
  | .leaf i cs, k => if Nat.beq i k = true then cs else []
  | .node p l r, k => if Nat.blt k p = true then l.cols k else r.cols k

theorem ST.mem_rows_of_cols {k j : ℕ} : ∀ {t : ST}, j ∈ t.cols k → ∃ cs, (k, cs) ∈ t.rows ∧ j ∈ cs
  | .nil => by simp [ST.cols]
  | .leaf i cs => by
    unfold ST.cols ST.rows
    split
    · rename_i h; intro hj; exact ⟨cs, by simp [Nat.eq_of_beq_eq_true h], hj⟩
    · simp
  | .node p l r => by
    unfold ST.cols ST.rows
    split
    · intro hj
      obtain ⟨cs, h1, h2⟩ := ST.mem_rows_of_cols hj
      exact ⟨cs, List.mem_append.2 (Or.inl h1), h2⟩
    · intro hj
      obtain ⟨cs, h1, h2⟩ := ST.mem_rows_of_cols hj
      exact ⟨cs, List.mem_append.2 (Or.inr h1), h2⟩

theorem ST.mem_of_mem_rows {t : ST} {i j : ℕ} {cs : List ℕ} (h : (i, cs) ∈ t.rows) (hj : j ∈ cs) : Mem t.br i j :=
  ⟨(i, mk cs), List.mem_map.2 ⟨(i, cs), h, rfl⟩, rfl, testBit_mk.2 hj⟩

theorem ST.mem_of_cols {t : ST} {k j : ℕ} (h : j ∈ t.cols k) : Mem t.br k j := by
  obtain ⟨cs, h1, h2⟩ := ST.mem_rows_of_cols h
  exact ST.mem_of_mem_rows h1 h2

theorem ST.mem_rows_of_mem {t : ST} {i j : ℕ} (h : Mem t.br i j) : ∃ cs, (i, cs) ∈ t.rows ∧ j ∈ cs := by
  obtain ⟨e, he, rfl, hj⟩ := h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he
  exact ⟨a.2, ha, testBit_mk.1 hj⟩

/-- bit mask of row `k` -/
def ST.look (t : ST) (k : ℕ) : ℕ := mk (t.cols k)

theorem ST.mem_of_look {t : ST} {k j : ℕ} (h : (t.look k).testBit j = true) : Mem t.br k j :=
  ST.mem_of_cols (testBit_mk.1 h)

def subMask (a r : ℕ) : Bool := Nat.beq (a ||| r) r

theorem subMask_sound {a r j : ℕ} (h : subMask a r = true) (ha : a.testBit j = true) : r.testBit j = true := by
  have h1 := Nat.eq_of_beq_eq_true h
  rw [← h1, Nat.testBit_or, ha]; rfl

/-- containment `σ ⊆ R` -/
def sub (σ R : ST) : Bool := σ.rows.all fun a => subMask (mk a.2) (R.look a.1)

theorem sub_sound {σ R : ST} (h : sub σ R = true) {i j : ℕ} (hm : Mem σ.br i j) : Mem R.br i j := by
  obtain ⟨cs, hr, hj⟩ := ST.mem_rows_of_mem hm
  have k := List.all_eq_true.1 h _ hr
  exact ST.mem_of_look (subMask_sound k (testBit_mk.2 hj))

/-- OR of `f k` over a column list -/
def orOver (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks => f k ||| orOver f ks

theorem testBit_orOver {f : ℕ → ℕ} {j : ℕ} : ∀ {ks : List ℕ}, (orOver f ks).testBit j = true →
    ∃ k ∈ ks, (f k).testBit j = true
  | [] => by simp [orOver]
  | k :: ks => by
    simp only [orOver, Nat.testBit_or, Bool.or_eq_true]
    rintro (h | h)
    · exact ⟨k, List.mem_cons_self, h⟩
    · obtain ⟨k', hk', h'⟩ := testBit_orOver h
      exact ⟨k', List.mem_cons_of_mem _ hk', h'⟩

/-- row `i` of `A ∘ B` -/
def comp2 (A B : ST) (i : ℕ) : ℕ := orOver B.look (A.cols i)

theorem mem_comp2 {A B : ST} {i j : ℕ} (h : (comp2 A B i).testBit j = true) : ∃ k, Mem A.br i k ∧ Mem B.br k j := by
  obtain ⟨k, hk, h⟩ := testBit_orOver h
  exact ⟨k, ST.mem_of_cols hk, ST.mem_of_look h⟩

/-- row `i` of `A ∘ R ∘ B` -/
def comp3 (A R B : ST) (i : ℕ) : ℕ := orOver (fun k => orOver B.look (R.cols k)) (A.cols i)

theorem mem_comp3 {A R B : ST} {i j : ℕ} (h : (comp3 A R B i).testBit j = true) :
    ∃ k l, Mem A.br i k ∧ Mem R.br k l ∧ Mem B.br l j := by
  obtain ⟨k, hk, h⟩ := testBit_orOver h
  obtain ⟨l, hl, h⟩ := testBit_orOver h
  exact ⟨k, l, ST.mem_of_cols hk, ST.mem_of_cols hl, ST.mem_of_look h⟩

/-! ### Stores -/

/-- a closed summary: `hc` = tree path of the dominating closed summary per atom of the group at `q`; `cv` = per
atom, per row of that summary (in `rows` order), the hinted middle columns; `hb` = bracket hints -/
structure CItem where
  p : ℕ
  q : ℕ
  rel : ST
  hc : List ℕ
  cv : List (List (List ℕ))
  hb : List (ℕ × Color × Color × ℕ × ℕ)

structure AItem where
  r : ℕ
  rel : ST
  h : ℕ

inductive CT
  | leaf : CItem → CT
  | node : CT → CT → CT

def CT.toList : CT → List CItem
  | .leaf s => [s]
  | .node l r => l.toList ++ r.toList

def CT.get : CT → ℕ → CItem
  | .leaf s, _ => s
  | .node l r, k => if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)

def CT.all (f : CItem → Bool) : CT → Bool
  | .leaf s => f s
  | .node l r => l.all f && r.all f

theorem CT.get_mem : ∀ (t : CT) (k : ℕ), t.get k ∈ t.toList
  | .leaf s, _ => by simp [CT.get, CT.toList]
  | .node l r, k => by
    unfold CT.get CT.toList
    split
    · exact List.mem_append.2 (Or.inl (CT.get_mem l _))
    · exact List.mem_append.2 (Or.inr (CT.get_mem r _))

theorem CT.all_iff {f : CItem → Bool} : ∀ {t : CT}, t.all f = true ↔ ∀ s ∈ t.toList, f s = true
  | .leaf s => by simp [CT.all, CT.toList]
  | .node l r => by
    simp only [CT.all, CT.toList, Bool.and_eq_true, List.mem_append, CT.all_iff (t := l), CT.all_iff (t := r)]
    constructor
    · rintro ⟨h1, h2⟩ s (hs | hs)
      · exact h1 s hs
      · exact h2 s hs
    · intro h; exact ⟨fun s hs => h s (Or.inl hs), fun s hs => h s (Or.inr hs)⟩

theorem CT.all_node {f : CItem → Bool} {l r : CT} (hl : l.all f = true) (hr : r.all f = true) :
    (CT.node l r).all f = true := by simp [CT.all, hl, hr]

abbrev AStore := List (ℕ × List AItem)

def grp : AStore → ℕ → List AItem
  | [], _ => []
  | g :: gs, key => if Nat.beq g.1 key = true then g.2 else grp gs key

theorem mem_grp {key : ℕ} {a : AItem} : ∀ {S : AStore}, a ∈ grp S key → ∃ g ∈ S, g.1 = key ∧ a ∈ g.2
  | [] => by simp [grp]
  | g :: gs => by
    unfold grp
    split
    · rename_i h; intro ha; exact ⟨g, List.mem_cons_self, Nat.eq_of_beq_eq_true h, ha⟩
    · intro ha
      obtain ⟨g', hg', h'⟩ := mem_grp (S := gs) ha
      exact ⟨g', List.mem_cons_of_mem _ hg', h'⟩

def nth : List AItem → ℕ → Option AItem
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: l, n + 1 => nth l n

theorem mem_of_nth {a : AItem} : ∀ {l : List AItem} {n : ℕ}, nth l n = some a → a ∈ l
  | [], _ => by simp [nth]
  | b :: l, 0 => by simp only [nth, Option.some.injEq]; rintro rfl; exact List.mem_cons_self
  | b :: l, n + 1 => by
    simp only [nth]; intro h; exact List.mem_cons_of_mem _ (mem_of_nth h)

def findHint : List (ℕ × Color × Color × ℕ × ℕ) → ℕ → Color → Color → ℕ → ℕ
  | [], _, _, _, _ => 0
  | h :: hs, p0, x, y, p3 =>
    if (Nat.beq h.1 p0 && ceq h.2.1 x && ceq h.2.2.1 y && Nat.beq h.2.2.2.1 p3) = true then h.2.2.2.2
    else findHint hs p0 x y p3

def allZip (f : AItem → ℕ → List (List ℕ) → Bool) : List AItem → List ℕ → List (List (List ℕ)) → Bool
  | [], _, _ => true
  | _ :: _, [], _ => false
  | _ :: _, _ :: _, [] => false
  | a :: as, k :: ks, c :: cs => f a k c && allZip f as ks cs

theorem allZip_sound {f : AItem → ℕ → List (List ℕ) → Bool} : ∀ {as : List AItem} {ks : List ℕ}
    {cs : List (List (List ℕ))}, allZip f as ks cs = true → ∀ a ∈ as, ∃ k c, f a k c = true
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp [allZip]
  | _ :: _, _ :: _, [] => by simp [allZip]
  | a :: as, k :: ks, c :: cs => by
    simp only [allZip, Bool.and_eq_true]
    rintro ⟨h1, h2⟩ a' ha'
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact ⟨k, c, h1⟩
    · exact allZip_sound h2 a' ha'

/-! ### Cover hints for concatenation -/

/-- every row `(i, cs)` of `σ` lies inside the OR of rows `k` of `A` over the hinted columns `k` of row `i` of `s` -/
def covOK (s A : ST) : List (ℕ × List ℕ) → List (List ℕ) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | r :: rs, ks :: hs =>
    subMask (mk r.2) (orOver (fun k => if (s.look r.1).testBit k = true then A.look k else 0) ks) && covOK s A rs hs

theorem covOK_sound {s A : ST} : ∀ {σr : List (ℕ × List ℕ)} {h : List (List ℕ)}, covOK s A σr h = true →
    ∀ i cs j, (i, cs) ∈ σr → j ∈ cs → ∃ k, Mem s.br i k ∧ Mem A.br k j
  | [], _, _ => by simp
  | _ :: _, [], hc => by simp [covOK] at hc
  | r :: rs, ks :: hs, hc => by
    unfold covOK at hc
    simp only [Bool.and_eq_true] at hc
    intro i cs j hr hj
    rcases List.mem_cons.1 hr with rfl | hr
    · obtain ⟨k, -, hk⟩ := testBit_orOver (subMask_sound hc.1 (testBit_mk.2 hj))
      split at hk
      · rename_i hs1
        exact ⟨k, ST.mem_of_look hs1, ST.mem_of_look hk⟩
      · simp at hk
    · exact covOK_sound hc.2 i cs j hr hj

/-! ### The checks -/

/-- atom `a` lies inside the row-wise relation `f` -/
def inside (a : ST) (f : ℕ → ℕ) : Bool := a.rows.all fun r => subMask (mk r.2) (f r.1)

theorem inside_sound {a : ST} {f : ℕ → ℕ} (h : inside a f = true) {i j : ℕ} (hm : Mem a.br i j) :
    (f i).testBit j = true := by
  obtain ⟨cs, hr, hj⟩ := ST.mem_rows_of_mem hm
  exact subMask_sound (List.all_eq_true.1 h _ hr) (testBit_mk.2 hj)

/-- bracket pair around `R`, row `i` -/
def brS (G : Color → ST) (x y : Color) (R : ST) (i : ℕ) : ℕ :=
  comp3 (G x) R (G y) i ||| comp3 (G (oth x)) R (G (oth y)) i

/-- bracket pair around nothing, row `i` -/
def brE (G : Color → ST) (x y : Color) (i : ℕ) : ℕ :=
  comp2 (G x) (G y) i ||| comp2 (G (oth x)) (G (oth y)) i

def domA (S : AStore) (key r : ℕ) (f : ℕ → ℕ) : Bool :=
  (grp S key).any fun a => Nat.beq a.r r && inside a.rel f

def hintA (S : AStore) (key idx r : ℕ) (f : ℕ → ℕ) : Bool :=
  match nth (grp S key) idx with
  | some a => Nat.beq a.r r && inside a.rel f
  | none => false

def ckA (W : Edges) (G : Color → ST) (S : AStore) : Bool :=
  W.all fun e => !isC1 e.2.1 || domA S e.1 e.2.2 (G c1).look

def ckE (W : Edges) (G : Color → ST) (S : AStore) (e : ℕ × Color × ℕ) : Bool :=
  W.all fun f => !(Nat.beq e.2.2 f.1) || isC1 e.2.1 || isC1 f.2.1 || domA S e.1 f.2.2 (brE G e.2.1 f.2.1)

def ckB (W : Edges) (G : Color → ST) (S : AStore) (s : CItem) : Bool :=
  W.all fun e => !(Nat.beq e.2.2 s.p) || isC1 e.2.1 || W.all fun f => !(Nat.beq s.q f.1) || isC1 f.2.1 ||
    hintA S e.1 (findHint s.hb e.1 e.2.1 f.2.1 f.2.2) f.2.2 (brS G e.2.1 f.2.1 s.rel)

/-- every atom is dominated by the hinted closed summary -/
def ckD (T : CT) (S : AStore) : Bool :=
  S.all fun g => g.2.all fun a =>
    Nat.beq (T.get a.h).p g.1 && (Nat.beq (T.get a.h).q a.r && sub (T.get a.h).rel a.rel)

def ckC (T : CT) (S : AStore) (s : CItem) : Bool :=
  S.all fun g => !(Nat.beq g.1 s.q) ||
    allZip (fun a k c => Nat.beq (T.get k).p s.p && (Nat.beq (T.get k).q a.r &&
      covOK s.rel a.rel (T.get k).rel.rows c)) g.2 s.hc s.cv

def ckF (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (s : CItem) : Bool :=
  !(Ws.any fun p => Nat.beq p s.p) || !(Nat.beq s.q Wf) ||
    s.rel.rows.any fun a => (Gs.any fun i => Nat.beq i a.1) && (mk a.2).testBit Gf

def ckItem (W : Edges) (G : Color → ST) (T : CT) (S : AStore) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ)
    (s : CItem) : Bool :=
  ckB W G S s && ckC T S s && ckF Ws Wf Gs Gf s

structure Check (W : Edges) (G : Color → ST) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (T : CT) (S : AStore) :
    Prop where
  h0 : (Ws.all fun p => !(Nat.beq p Wf)) = true
  h1 : ckA W G S = true
  h2 : W.all (ckE W G S) = true
  h3 : T.all (ckItem W G T S Ws Wf Gs Gf) = true
  h4 : ckD T S = true

def toGA (G : Color → ST) : GA := fun c => (G c).br

def CGood (G : GA) (T : CT) (p q : ℕ) (w : Shape) : Prop :=
  ∃ s ∈ T.toList, s.p = p ∧ s.q = q ∧ ∀ i j, Mem s.rel.br i j → Sem G w i j

def AGood (G : GA) (S : AStore) (m q : ℕ) (w : Shape) : Prop :=
  ∃ g ∈ S, g.1 = m ∧ ∃ a ∈ g.2, a.r = q ∧ ∀ i j, Mem a.rel.br i j → Sem G w i j

theorem agood_of_domA {G : GA} {S : AStore} {m q : ℕ} {f : ℕ → ℕ} {w : Shape}
    (h : domA S m q f = true) (hf : ∀ i j, (f i).testBit j = true → Sem G w i j) : AGood G S m q w := by
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at h
  obtain ⟨g, hg, hk, hag⟩ := mem_grp ha
  exact ⟨g, hg, hk, a, hag, Nat.eq_of_beq_eq_true h.1, fun i j hm => hf i j (inside_sound h.2 hm)⟩

theorem agood_of_hintA {G : GA} {S : AStore} {m idx q : ℕ} {f : ℕ → ℕ} {w : Shape}
    (h : hintA S m idx q f = true) (hf : ∀ i j, (f i).testBit j = true → Sem G w i j) : AGood G S m q w := by
  unfold hintA at h
  split at h
  · rename_i a hn
    simp only [Bool.and_eq_true] at h
    obtain ⟨g, hg, hk, hag⟩ := mem_grp (mem_of_nth hn)
    exact ⟨g, hg, hk, a, hag, Nat.eq_of_beq_eq_true h.1, fun i j hm => hf i j (inside_sound h.2 hm)⟩
  · exact absurd h (by decide)

section
variable {W : Edges} {G : Color → ST} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ} {T : CT} {S : AStore}

theorem sem_brS {x y : Color} {t : Bool} {w1 : Shape} (hx : Brk x) (hy : Brk y) (hp : PopOK t x y)
    {R : ST} (hR : ∀ i j, Mem R.br i j → Sem (toGA G) w1 i j)
    {i j : ℕ} (hij : (brS G x y R i).testBit j = true) : Sem (toGA G) (.pair .nil w1 t) i j := by
  unfold brS at hij
  rw [Nat.testBit_or, Bool.or_eq_true] at hij
  rcases hij with h | h
  · obtain ⟨k, l, h1, h2, h3⟩ := mem_comp3 h
    exact sem_wrap hx hy hp h1 (hR _ _ h2) h3
  · obtain ⟨k, l, h1, h2, h3⟩ := mem_comp3 h
    exact sem_wrap (brk_oth hx) (brk_oth hy) (popOK_oth hx hy hp) h1 (hR _ _ h2) h3

theorem sem_brE {x y : Color} {t : Bool} (hx : Brk x) (hy : Brk y) (hp : PopOK t x y)
    {i j : ℕ} (hij : (brE G x y i).testBit j = true) :
    Sem (toGA G) (.pair .nil .nil t) i j := by
  unfold brE at hij
  rw [Nat.testBit_or, Bool.or_eq_true] at hij
  have s0 : ∀ a, Sem (toGA G) .nil a a := fun a => ⟨[], MS.nil, rfl⟩
  rcases hij with h | h
  · obtain ⟨k, h1, h3⟩ := mem_comp2 h
    exact sem_wrap hx hy hp h1 (s0 k) h3
  · obtain ⟨k, h1, h3⟩ := mem_comp2 h
    exact sem_wrap (brk_oth hx) (brk_oth hy) (popOK_oth hx hy hp) h1 (s0 k) h3

theorem item_of_mem (h : Check W G Ws Wf Gs Gf T S) {s : CItem} (hs : s ∈ T.toList) :
    ckB W G S s = true ∧ ckC T S s = true ∧ ckF Ws Wf Gs Gf s = true := by
  have k := CT.all_iff.1 h.h3 s hs
  unfold ckItem at k
  simp only [Bool.and_eq_true] at k
  exact ⟨k.1.1, k.1.2, k.2⟩

theorem good_step (h : Check W G Ws Wf Gs Gf T S) {p m q : ℕ} {w wa : Shape}
    (h1 : (p = m ∧ w = .nil) ∨ CGood (toGA G) T p m w) (h2 : AGood (toGA G) S m q wa) :
    CGood (toGA G) T p q (w ++ wa) := by
  obtain ⟨g, hg, hgm, a, ha, haq, has⟩ := h2
  subst hgm; subst haq
  rcases h1 with ⟨hpm, hw⟩ | ⟨s, hs, hsp, hsq, hRs⟩
  · subst hpm; subst hw
    have k := List.all_eq_true.1 (List.all_eq_true.1 h.h4 g hg) a ha
    simp only [Bool.and_eq_true] at k
    obtain ⟨k1, k2, k3⟩ := k
    refine ⟨_, CT.get_mem T a.h, Nat.eq_of_beq_eq_true k1, Nat.eq_of_beq_eq_true k2, ?_⟩
    intro i j hm
    simpa using has i j (sub_sound k3 hm)
  · subst hsp
    have k := List.all_eq_true.1 (item_of_mem h hs).2.1 g hg
    rw [← hsq] at k
    simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at k
    obtain ⟨kk, c, hk⟩ := allZip_sound k a ha
    simp only [Bool.and_eq_true] at hk
    obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨_, CT.get_mem T kk, Nat.eq_of_beq_eq_true k1, Nat.eq_of_beq_eq_true k2, ?_⟩
    intro i j hij
    obtain ⟨cs, hr, hj⟩ := ST.mem_rows_of_mem hij
    obtain ⟨l, m1, m2⟩ := covOK_sound k3 i cs j hr hj
    exact (hRs _ _ m1).append (has _ _ m2)

theorem sound (h : Check W G Ws Wf Gs Gf T S) {et : List Color} {w : Shape} (hm : MS et w) :
    ∀ p q, et ≠ [] → Run W p et q → CGood (toGA G) T p q w := by
  induction hm with
  | nil => intro p q hne; exact absurd rfl hne
  | @skip et w hm ih =>
    intro p q _ hr
    obtain ⟨m, hr1, hr2⟩ := (run_append _ _ _ _).1 hr
    have hr2 := run_single.1 hr2
    have hat : AGood (toGA G) S m q (.skip .nil) := by
      have k := List.all_eq_true.1 h.h1 _ hr2
      have k : domA S m q (G c1).look = true := by simpa [isC1] using k
      refine agood_of_domA k ?_
      intro i j hij
      exact ⟨[c1], by simpa using MS.skip MS.nil, runG_single.2 (ST.mem_of_look hij)⟩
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
    have hat : AGood (toGA G) S m q (.pair .nil w1 t) := by
      by_cases he : et1 = []
      · subst he
        have hw1 := hm1.nil_of_nil rfl
        have hmm : m1 = m2 := hr2
        subst hmm; subst hw1
        have k := List.all_eq_true.1 (List.all_eq_true.1 h.h2 _ hrx) _ hry
        have k : domA S m q (brE G x y) = true := by simpa [Nat.beq_refl, hx1, hy1] using k
        exact agood_of_domA k (fun i j hij => sem_brE hx hy hp hij)
      · obtain ⟨s, hs, rfl, rfl, hRs⟩ := ih1 m1 m2 he hr2
        have k := List.all_eq_true.1 (item_of_mem h hs).1 _ hrx
        dsimp only at k
        simp only [Nat.beq_refl, hx1, Bool.not_true, Bool.false_or, Bool.or_false] at k
        have k := List.all_eq_true.1 k _ hry
        dsimp only at k
        simp only [Nat.beq_refl, hy1, Bool.not_true, Bool.false_or, Bool.or_false] at k
        exact agood_of_hintA k (fun i j hij => sem_brS hx hy hp hRs hij)
    have key : CGood (toGA G) T p q (w ++ (.pair .nil w1 t)) := by
      refine good_step h ?_ hat
      by_cases he : et = []
      · subst he; exact Or.inl ⟨hr1, hm.nil_of_nil rfl⟩
      · exact Or.inr (ih p m he hr1)
    simpa using key

/-- **Certificate soundness (sparse version).** -/
theorem cert_sound (h : Check W G Ws Wf Gs Gf T S) {et : List Color} {p : ℕ} (hp : p ∈ Ws)
    (hr : Run W p et Wf) {w : Shape} (hm : MS et w) :
    ∃ et', MS et' w ∧ ∃ i ∈ Gs, RunG (toGA G) i et' Gf := by
  have hne : et ≠ [] := by
    rintro rfl
    have e : p = Wf := hr
    have k := List.all_eq_true.1 h.h0 p hp
    rw [e, Nat.beq_refl] at k; exact absurd k (by decide)
  obtain ⟨s, hs, hsp, hsq, hsem⟩ := sound h hm _ _ hne hr
  have k := (item_of_mem h hs).2.2
  unfold ckF at k
  have hp' : (Ws.any fun q => Nat.beq q s.p) = true := List.any_eq_true.2 ⟨p, hp, hsp ▸ Nat.beq_refl _⟩
  simp only [hp', hsq, Nat.beq_refl, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true] at k
  obtain ⟨a, ha, ⟨i, hi, hia⟩, hf⟩ := k
  have hia := Nat.eq_of_beq_eq_true hia
  obtain ⟨et', ms, r⟩ := hsem a.1 Gf (ST.mem_of_mem_rows ha (testBit_mk.1 hf))
  exact ⟨et', ms, a.1, hia ▸ hi, r⟩

end

noncomputable section

/-! ### Data helpers (nothing to prove) -/

def unpkQ (b c h : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih h => Nat.mod h (Nat.pow 2 b) :: ih (Nat.shiftRight h b)) c h

def unpkHQ (b r h : ℕ) : List (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List (List ℕ)) (fun _ => [])
    (fun _ ih h => unpkQ b (Nat.mod h (Nat.pow 2 b)) (Nat.shiftRight h b) ::
      ih (Nat.shiftRight (Nat.shiftRight h b) (Nat.mul (Nat.mod h (Nat.pow 2 b)) b))) r h

/-- a search tree of lists, keyed by states -/
inductive KT (α : Type)
  | nil : KT α
  | leaf : ℕ → List α → KT α
  | node : ℕ → KT α → KT α → KT α

variable {α : Type}

def KT.get (t : KT α) (k : ℕ) : List α :=
  KT.rec (motive := fun _ => List α) [] (fun i v => Bool.rec [] v (Nat.beq i k)) (fun p _ _ a b => Bool.rec a b (Nat.ble p k)) t

def KT.toL : KT α → List (ℕ × List α)
  | .nil => []
  | .leaf i v => [(i, v)]
  | .node _ a b => a.toL ++ b.toL

theorem KT.get_or {k : ℕ} : ∀ t : KT α, t.get k = [] ∨ (k, t.get k) ∈ t.toL
  | .nil => Or.inl rfl
  | .leaf i v => by
    show (Bool.rec [] v (Nat.beq i k) : List α) = [] ∨ (k, (Bool.rec [] v (Nat.beq i k) : List α)) ∈ [(i, v)]
    cases h : Nat.beq i k
    · exact Or.inl rfl
    · right; rw [Nat.eq_of_beq_eq_true h]; exact List.mem_singleton.2 rfl
  | .node p a b => by
    show (Bool.rec (a.get k) (b.get k) (Nat.ble p k) : List α) = [] ∨
      (k, (Bool.rec (a.get k) (b.get k) (Nat.ble p k) : List α)) ∈ a.toL ++ b.toL
    cases Nat.ble p k
    · exact (KT.get_or a).imp id fun h => List.mem_append.2 (Or.inl h)
    · exact (KT.get_or b).imp id fun h => List.mem_append.2 (Or.inr h)

/-! ### Recursor forms -/

def and' (a b : Bool) : Bool := Bool.rec false b a
theorem and'_iff {a b : Bool} : and' a b = true ↔ a = true ∧ b = true := by cases a <;> simp [and']

def allQ (f : α → Bool) (l : List α) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => Bool.rec false ih (f a)) l
theorem allQ_mem {f : α → Bool} : ∀ {l : List α}, allQ f l = true → ∀ a ∈ l, f a = true
  | [], _ => by simp
  | b :: l, h => by
    have h : and' (f b) (allQ f l) = true := h
    rw [and'_iff] at h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact allQ_mem h.2 a ha

def mkQ (cs : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun c _ ih => Nat.lor (Nat.shiftLeft 1 c) ih) cs
theorem mkQ_eq : ∀ cs, mkQ cs = mk cs
  | [] => rfl
  | c :: cs => by show Nat.lor (Nat.shiftLeft 1 c) (mkQ cs) = _; rw [mkQ_eq cs]; rfl

def colsQ (t : ST) (k : ℕ) : List ℕ :=
  ST.rec (motive := fun _ => List ℕ) [] (fun i cs => Bool.rec [] cs (Nat.beq i k)) (fun p _ _ a b => Bool.rec a b (Nat.ble p k)) t
theorem colsQ_eq (k : ℕ) : ∀ t : ST, colsQ t k = t.cols k
  | .nil => rfl
  | .leaf i cs => by
    show (Bool.rec [] cs (Nat.beq i k) : List ℕ) = if Nat.beq i k = true then cs else []
    cases Nat.beq i k <;> rfl
  | .node p l r => by
    show (Bool.rec (colsQ l k) (colsQ r k) (Nat.ble p k) : List ℕ) = if Nat.blt k p = true then l.cols k else r.cols k
    rw [colsQ_eq k l, colsQ_eq k r]
    by_cases h : p ≤ k
    · rw [Nat.ble_eq_true_of_le h, ite_eq_right (by rw [Nat.blt_eq]; omega)]
    · have h1 : Nat.ble p k = false := by
        cases h2 : Nat.ble p k
        · rfl
        · exact absurd (Nat.le_of_ble_eq_true h2) h
      rw [h1, ite_eq_left (by rw [Nat.blt_eq]; omega)]

def lookQ (t : ST) (k : ℕ) : ℕ := mkQ (colsQ t k)
theorem lookQ_eq (t : ST) (k : ℕ) : lookQ t k = t.look k := by unfold lookQ ST.look; rw [mkQ_eq, colsQ_eq]

def subQ (a r : ℕ) : Bool := Nat.beq (Nat.lor a r) r
theorem subQ_eq (a r : ℕ) : subQ a r = subMask a r := rfl

def orQ (f : ℕ → ℕ) (ks : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun k _ ih => Nat.lor (f k) ih) ks
theorem orQ_eq (f : ℕ → ℕ) : ∀ ks, orQ f ks = orOver f ks
  | [] => rfl
  | k :: ks => by show Nat.lor (f k) (orQ f ks) = _; rw [orQ_eq f ks]; rfl

def comp3Q (A R B : ST) (i : ℕ) : ℕ := orQ (fun k => orQ (lookQ B) (colsQ R k)) (colsQ A i)
theorem comp3Q_eq (A R B : ST) (i : ℕ) : comp3Q A R B i = comp3 A R B i := by
  unfold comp3Q comp3
  rw [orQ_eq, colsQ_eq]; congr 1; funext k; rw [orQ_eq, colsQ_eq]; congr 1; funext l; exact lookQ_eq B l

def insideQ (a : ST) (f : ℕ → ℕ) : Bool :=
  ST.rec (motive := fun _ => Bool) true (fun i cs => subQ (mkQ cs) (f i)) (fun _ _ _ a b => Bool.rec false b a) a
theorem insideQ_eq {f g : ℕ → ℕ} (hf : ∀ i, f i = g i) : ∀ {a : ST}, insideQ a f = true → inside a g = true
  | .nil, _ => rfl
  | .leaf i cs, h => by
    have h : subQ (mkQ cs) (f i) = true := h
    rw [mkQ_eq, hf, subQ_eq] at h
    simpa [inside, ST.rows] using h
  | .node p a b, h => by
    have h : and' (insideQ a f) (insideQ b f) = true := h
    rw [and'_iff] at h
    have h1 := insideQ_eq hf h.1; have h2 := insideQ_eq hf h.2
    unfold inside at h1 h2 ⊢
    rw [ST.rows, List.all_append, h1, h2]; rfl

def tbQ (m k : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m k) 2) 1
theorem tbQ_eq (m k : ℕ) (h : tbQ m k = true) : m.testBit k = true := by
  have h := Nat.eq_of_beq_eq_true h
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow]; exact h

/-- one row of the cover check -/
def rowQ (s A : ST) (i : ℕ) (cs ks : List ℕ) : Bool :=
  subQ (mkQ cs) (orQ (fun k => Bool.rec 0 (lookQ A k) (tbQ (lookQ s i) k)) ks)

theorem orOver_mono {f g : ℕ → ℕ} (h : ∀ k j, (f k).testBit j = true → (g k).testBit j = true) : ∀ {ks : List ℕ} {j : ℕ},
    (orOver f ks).testBit j = true → (orOver g ks).testBit j = true
  | [], j, h0 => by simp [orOver] at h0
  | k :: ks, j, h0 => by
    simp only [orOver, Nat.testBit_or, Bool.or_eq_true] at h0 ⊢
    exact h0.imp (h k j) (orOver_mono h)

theorem subMask_of {a r : ℕ} (h : ∀ j, a.testBit j = true → r.testBit j = true) : subMask a r = true := by
  unfold subMask
  have : a ||| r = r := by
    apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_or]
    cases h1 : a.testBit j
    · simp
    · rw [h j h1]; rfl
  rw [this]; exact Nat.beq_refl r

theorem rowQ_ok {s A : ST} {i : ℕ} {cs ks : List ℕ} (h : rowQ s A i cs ks = true) :
    subMask (mk cs) (orOver (fun k => if (s.look i).testBit k = true then A.look k else 0) ks) = true := by
  unfold rowQ at h
  rw [subQ_eq, mkQ_eq, orQ_eq] at h
  refine subMask_of fun j hj => orOver_mono ?_ (subMask_sound h hj)
  intro k j hk
  cases h1 : tbQ (lookQ s i) k
  · rw [h1] at hk; simp at hk
  · rw [h1] at hk
    have h2 := tbQ_eq _ _ h1
    rw [lookQ_eq] at h2
    rw [ite_eq_left h2, ← lookQ_eq]; exact hk

def covT (s A : ST) (t : ST) : (List (List ℕ) → Bool) → List (List ℕ) → Bool :=
  ST.rec (motive := fun _ => (List (List ℕ) → Bool) → List (List ℕ) → Bool) (fun k h => k h)
    (fun i cs k h => List.rec (motive := fun _ => Bool) false (fun ks hs _ => Bool.rec false (k hs) (rowQ s A i cs ks)) h)
    (fun _ _ _ a b k h => a (b k) h) t

theorem covT_ok {s A : ST} : ∀ (t : ST) {k : List (List ℕ) → Bool} {rs : List (ℕ × List ℕ)}
    (_ : ∀ h, k h = true → covOK s A rs h = true) {h : List (List ℕ)}, covT s A t k h = true →
    covOK s A (t.rows ++ rs) h = true
  | .nil, _, _, hk, h, hc => hk h hc
  | .leaf i cs, k, rs, hk, [], hc => by exact absurd hc (by simp [covT])
  | .leaf i cs, k, rs, hk, ks :: hs, hc => by
    have hc : and' (rowQ s A i cs ks) (k hs) = true := hc
    rw [and'_iff] at hc
    show covOK s A ((i, cs) :: rs) (ks :: hs) = true
    unfold covOK
    rw [rowQ_ok hc.1, hk hs hc.2]; rfl
  | .node p a b, k, rs, hk, h, hc => by
    rw [ST.rows, List.append_assoc]
    exact covT_ok a (fun h' hh => covT_ok b hk hh) hc

def getQ (t : CT) : ℕ → CItem :=
  CT.rec (motive := fun _ => ℕ → CItem) (fun s _ => s)
    (fun _ _ a b k => Bool.rec (b (Nat.div k 2)) (a (Nat.div k 2)) (Nat.beq (Nat.mod k 2) 0)) t
theorem getQ_eq : ∀ (t : CT) (k : ℕ), getQ t k = t.get k
  | .leaf s, _ => rfl
  | .node l r, k => by
    show (Bool.rec (getQ r (k / 2)) (getQ l (k / 2)) (Nat.beq (k % 2) 0) : CItem) = if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)
    rw [getQ_eq l, getQ_eq r]
    by_cases h : k % 2 = 0
    · rw [ite_eq_left h, h]; rfl
    · have h1 : k % 2 = 1 := by omega
      rw [ite_eq_right h, h1]; rfl

/-- one atom of the concatenation check -/
def atQ (T : CT) (sp : ℕ) (srel : ST) (ar : ℕ) (arel : ST) (k : ℕ) (c : List (List ℕ)) : Bool :=
  CItem.rec (motive := fun _ => Bool) (fun p q rel _ _ _ =>
    Bool.rec false (Bool.rec false (covT srel arel rel (fun _ => true) c) (Nat.beq q ar)) (Nat.beq p sp)) (getQ T k)

theorem atQ_ok {T : CT} {sp : ℕ} {srel : ST} {a : AItem} {k : ℕ} {c : List (List ℕ)} (h : atQ T sp srel a.r a.rel k c = true) :
    (Nat.beq (T.get k).p sp && (Nat.beq (T.get k).q a.r && covOK srel a.rel (T.get k).rel.rows c)) = true := by
  unfold atQ at h
  rw [getQ_eq] at h
  have h : and' (Nat.beq (T.get k).p sp) (and' (Nat.beq (T.get k).q a.r) (covT srel a.rel (T.get k).rel (fun _ => true) c)) = true := h
  rw [and'_iff, and'_iff] at h
  have h3 := covT_ok (T.get k).rel (rs := []) (fun _ _ => by simp [covOK]) h.2.2
  rw [List.append_nil] at h3
  rw [h.1, h.2.1, h3]; rfl

def zipQ (T : CT) (sp : ℕ) (srel : ST) (as : List AItem) : List ℕ → List (List (List ℕ)) → Bool :=
  List.rec (motive := fun _ => List ℕ → List (List (List ℕ)) → Bool) (fun _ _ => true)
    (fun a _ ih ks cs => List.rec (motive := fun _ => Bool) false (fun k ks _ =>
      List.rec (motive := fun _ => Bool) false (fun c cs _ =>
        AItem.rec (motive := fun _ => Bool) (fun r rel _ => Bool.rec false (ih ks cs) (atQ T sp srel r rel k c)) a) cs) ks) as

theorem zipQ_ok {T : CT} {sp : ℕ} {srel : ST} : ∀ {as : List AItem} {ks : List ℕ} {cs : List (List (List ℕ))},
    zipQ T sp srel as ks cs = true →
    allZip (fun a k c => Nat.beq (T.get k).p sp && (Nat.beq (T.get k).q a.r && covOK srel a.rel (T.get k).rel.rows c)) as ks cs = true
  | [], _, _, _ => by simp [allZip]
  | a :: as, [], _, h => by exact absurd h (by simp [zipQ])
  | a :: as, k :: ks, [], h => by exact absurd h (by simp [zipQ])
  | a :: as, k :: ks, c :: cs, h => by
    have h : and' (atQ T sp srel a.r a.rel k c) (zipQ T sp srel as ks cs) = true := h
    rw [and'_iff] at h
    unfold allZip
    rw [atQ_ok h.1, zipQ_ok h.2]; rfl

def findQ (hs : List (ℕ × Color × Color × ℕ × ℕ)) (p0 : ℕ) (x y : Color) (p3 : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun h _ ih =>
    Bool.rec ih (Bool.rec ih (Bool.rec ih (Bool.rec ih h.2.2.2.2 (ceq h.2.2.1 y)) (ceq h.2.1 x)) (Nat.beq h.2.2.2.1 p3)) (Nat.beq h.1 p0)) hs
theorem findQ_eq (p0 : ℕ) (x y : Color) (p3 : ℕ) : ∀ hs, findQ hs p0 x y p3 = findHint hs p0 x y p3
  | [] => rfl
  | h :: hs => by
    show (Bool.rec (findQ hs p0 x y p3) (Bool.rec (findQ hs p0 x y p3) (Bool.rec (findQ hs p0 x y p3)
      (Bool.rec (findQ hs p0 x y p3) h.2.2.2.2 (ceq h.2.2.1 y)) (ceq h.2.1 x)) (Nat.beq h.2.2.2.1 p3)) (Nat.beq h.1 p0) : ℕ) = _
    rw [findQ_eq p0 x y p3 hs, findHint]
    cases Nat.beq h.1 p0 <;> cases Nat.beq h.2.2.2.1 p3 <;> cases ceq h.2.1 x <;> cases ceq h.2.2.1 y <;> rfl

def nthQ (P : AItem → Bool) (l : List AItem) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => false) (fun a _ ih n => Nat.rec (P a) (fun n _ => ih n) n) l
theorem nthQ_ok {P : AItem → Bool} : ∀ {l : List AItem} {n : ℕ}, nthQ P l n = true → ∃ a, nth l n = some a ∧ P a = true
  | [], n, h => absurd h (by simp [nthQ])
  | a :: _, 0, h => ⟨a, rfl, h⟩
  | _ :: l, n + 1, h => nthQ_ok (l := l) (n := n) h

def brQ (G : Color → ST) (x y : Color) (R : ST) (i : ℕ) : ℕ :=
  Nat.lor (comp3Q (G x) R (G y) i) (comp3Q (G (oth x)) R (G (oth y)) i)
theorem brQ_eq (G : Color → ST) (x y : Color) (R : ST) (i : ℕ) : brQ G x y R i = brS G x y R i := by
  unfold brQ brS; rw [comp3Q_eq, comp3Q_eq]; rfl

/-- one bracket pair -/
def hintQ (AT : KT AItem) (key idx r : ℕ) (f : ℕ → ℕ) : Bool :=
  nthQ (fun a => AItem.rec (motive := fun _ => Bool) (fun r' rel _ => Bool.rec false (insideQ rel f) (Nat.beq r' r)) a) (AT.get key) idx

/-- **The check of one closed summary.** `I`, `O`: bracket edges into and out of a state; `AT`: atoms at a state -/
def ckQ (I O : KT (ℕ × Color)) (AT : KT AItem) (G : Color → ST) (T : CT) (F : CItem → Bool) (s : CItem) : Bool :=
  CItem.rec (motive := fun _ => Bool) (fun p q rel hc cv hb =>
    Bool.rec false (Bool.rec false (F s) (zipQ T p rel (AT.get q) hc cv))
      (allQ (fun e => allQ (fun f => hintQ AT e.1 (findQ hb e.1 e.2 f.2 f.1) f.1 (brQ G e.2 f.2 rel)) (O.get q)) (I.get p))) s

/-- everything checked once about the three trees -/
structure IdxOK (W : Edges) (S : AStore) (I O : KT (ℕ × Color)) (AT : KT AItem) : Prop where
  edge : (W.all fun e => isC1 e.2.1 || ((I.get e.2.2).any (fun a => Nat.beq a.1 e.1 && ceq a.2 e.2.1) &&
    (O.get e.1).any (fun a => Nat.beq a.1 e.2.2 && ceq a.2 e.2.1))) = true
  sub : AT.toL.map (fun x => grp S x.1) = AT.toL.map (·.2)
  all : S.map (fun g => AT.get g.1) = S.map (·.2)

/-- the keys of a search tree are in order -/
def KT.wf {α : Type} : KT α → Bool
  | .nil => true
  | .leaf _ _ => true
  | .node p a b => a.wf && b.wf && (a.toL.all fun x => Nat.blt x.1 p) && b.toL.all fun x => Nat.ble p x.1

theorem grp_append {k : ℕ} : ∀ {A B : AStore}, grp (A ++ B) k = if (A.any fun x => Nat.beq x.1 k) = true then grp A k else grp B k
  | [], B => by simp
  | x :: A, B => by
    rw [List.cons_append, grp, grp, grp_append (A := A), List.any_cons]
    cases Nat.beq x.1 k <;> simp only [Bool.false_or, Bool.true_or, ite_true, ite_false, Bool.false_eq_true]

theorem KT.get_of_wf {k : ℕ} {v : List AItem} : ∀ {t : KT AItem}, t.wf = true → (k, v) ∈ t.toL → t.get k = v ∧ grp t.toL k = v
  | .nil, _, h => by simp [KT.toL] at h
  | .leaf i w, _, h => by
    simp only [KT.toL, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, by simp [KT.toL, grp]⟩
    show (Bool.rec [] v (Nat.beq k k) : List AItem) = v
    rw [Nat.beq_refl]
  | .node p a b, h, hm => by
    simp only [KT.wf, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, h1⟩, h2⟩ := h
    have e : (KT.node p a b).get k = (Bool.rec (a.get k) (b.get k) (Nat.ble p k) : List AItem) := rfl
    rw [KT.toL, grp_append, e]
    rcases List.mem_append.1 hm with hm | hm
    · have hk := h1 _ hm
      have h3 : Nat.ble p k = false := by
        cases h : Nat.ble p k
        · rfl
        · have := Nat.le_of_ble_eq_true h; simp only at hk; omega
      have h4 : (a.toL.any fun x => Nat.beq x.1 k) = true := List.any_eq_true.2 ⟨_, hm, Nat.beq_refl k⟩
      rw [h3, h4]
      simpa using KT.get_of_wf ha hm
    · have hk := h2 _ hm
      have h3 : Nat.ble p k = true := Nat.ble_eq ▸ hk
      have h4 : (a.toL.any fun x => Nat.beq x.1 k) = false := by
        rw [List.any_eq_false]
        intro x hx h
        have := h1 x hx
        have := Nat.eq_of_beq_eq_true h
        simp only at hk; omega
      rw [h3, h4]
      simpa using KT.get_of_wf hb hm

theorem IdxOK.of_wf {W : Edges} {I O : KT (ℕ × Color)} {AT : KT AItem} (h : AT.wf = true)
    (edge : (W.all fun e => isC1 e.2.1 || ((I.get e.2.2).any (fun a => Nat.beq a.1 e.1 && ceq a.2 e.2.1) &&
      (O.get e.1).any (fun a => Nat.beq a.1 e.2.2 && ceq a.2 e.2.1))) = true) : IdxOK W AT.toL I O AT :=
  ⟨edge, List.map_congr_left fun _ hx => (KT.get_of_wf h hx).2, List.map_congr_left fun _ hx => (KT.get_of_wf h hx).1⟩

theorem ceq_eq {x y : Color} (h : ceq x y = true) : x = y := by cases x <;> cases y <;> simp_all [ceq]

theorem map_eq_mem {β : Type} {f g : α → β} : ∀ {l : List α}, l.map f = l.map g → ∀ a ∈ l, f a = g a
  | [], _ => by simp
  | b :: l, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h.1
    · exact map_eq_mem h.2 a ha

variable {W : Edges} {G : Color → ST} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ} {T : CT} {S : AStore}
  {I O : KT (ℕ × Color)} {AT : KT AItem}

theorem ckItem_of_ckQ (hX : IdxOK W S I O AT) {s : CItem} (h : ckQ I O AT G T (ckF Ws Wf Gs Gf) s = true) :
    ckItem W G T S Ws Wf Gs Gf s = true := by
  have h : and' (allQ (fun e => allQ (fun f => hintQ AT e.1 (findQ s.hb e.1 e.2 f.2 f.1) f.1 (brQ G e.2 f.2 s.rel)) (O.get s.q)) (I.get s.p))
    (and' (zipQ T s.p s.rel (AT.get s.q) s.hc s.cv) (ckF Ws Wf Gs Gf s)) = true := h
  rw [and'_iff, and'_iff] at h
  obtain ⟨hB, hC, hF⟩ := h
  have hE := List.all_eq_true.1 hX.edge
  have b : ckB W G S s = true := by
    refine List.all_eq_true.2 fun e he => ?_
    cases h1 : isC1 e.2.1
    swap; · simp
    cases h2 : Nat.beq e.2.2 s.p
    · simp
    simp only [Bool.not_true, Bool.false_or]
    refine List.all_eq_true.2 fun f hf => ?_
    cases h3 : isC1 f.2.1
    swap; · simp
    cases h4 : Nat.beq s.q f.1
    · simp
    simp only [Bool.not_true, Bool.false_or]
    have ke := hE e he; have kf := hE f hf
    rw [h1, Bool.false_or, Bool.and_eq_true] at ke
    rw [h3, Bool.false_or, Bool.and_eq_true] at kf
    obtain ⟨a, ha, hae⟩ := List.any_eq_true.1 ke.1
    obtain ⟨c, hc, hce⟩ := List.any_eq_true.1 kf.2
    rw [Bool.and_eq_true] at hae hce
    have a1 := Nat.eq_of_beq_eq_true hae.1; have a2 := ceq_eq hae.2
    have c1 := Nat.eq_of_beq_eq_true hce.1; have c2 := ceq_eq hce.2
    rw [Nat.eq_of_beq_eq_true h2] at ha
    rw [← Nat.eq_of_beq_eq_true h4] at hc
    have k := allQ_mem (allQ_mem hB a ha) c hc
    rw [a1, a2, c1, c2, findQ_eq] at k
    obtain ⟨x, hx, hxP⟩ := nthQ_ok k
    have hxP : and' (Nat.beq x.r f.2.2) (insideQ x.rel (brQ G e.2.1 f.2.1 s.rel)) = true := hxP
    rw [and'_iff] at hxP
    have hg : AT.get e.1 = grp S e.1 := by
      rcases KT.get_or (k := e.1) AT with h | h
      · rw [h] at hx; simp [nth] at hx
      · exact (map_eq_mem hX.sub _ h).symm
    unfold hintA
    rw [← hg, hx]
    simp only [hxP.1, insideQ_eq (brQ_eq G e.2.1 f.2.1 s.rel) hxP.2, Bool.and_self]
  have c : ckC T S s = true := by
    refine List.all_eq_true.2 fun g hg => ?_
    cases h1 : Nat.beq g.1 s.q
    · simp
    rw [Bool.not_true, Bool.false_or]
    have h2 : AT.get g.1 = g.2 := map_eq_mem hX.all g hg
    rw [Nat.eq_of_beq_eq_true h1] at h2
    rw [← h2]; exact zipQ_ok hC
  unfold ckItem
  rw [b, c, hF]; rfl

/-- the whole tree in recursor form -/
def allT (f : CItem → Bool) (t : CT) : Bool := CT.rec (motive := fun _ => Bool) f (fun _ _ a b => Bool.rec false b a) t

theorem all_of_ckQ (hX : IdxOK W S I O AT) : ∀ {t : CT}, allT (ckQ I O AT G T (ckF Ws Wf Gs Gf)) t = true →
    t.all (ckItem W G T S Ws Wf Gs Gf) = true
  | .leaf s, h => ckItem_of_ckQ hX h
  | .node a b, h => by
    have h : and' (allT (ckQ I O AT G T (ckF Ws Wf Gs Gf)) a) (allT (ckQ I O AT G T (ckF Ws Wf Gs Gf)) b) = true := h
    rw [and'_iff] at h
    exact CT.all_node (all_of_ckQ hX h.1) (all_of_ckQ hX h.2)

end

end Fam.Sym

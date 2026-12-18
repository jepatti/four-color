import FourColorGeometry.Sym.Cover

/-!
# Certificate soundness, sparse version (no `N × N` matrices)

Same theorem as `Cover.lean`. A relation is a search tree whose leaves are rows `(i, columns)`; a row's bit mask is
built from its column list only when needed. A lookup that goes the wrong way in the tree returns the empty row, so a
wrong tree can only make a check fail (no ordering invariant is needed for soundness). There is no state bound `N`.
-/

namespace FourColor.Sym.Sparse

open FourColor Color FourColor.Sym FourColor.Sym.Fast
open FourColor.Sym.Cover (ceq)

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

def CGood (G : GA) (T : CT) (p q : ℕ) (w : Chromogram) : Prop :=
  ∃ s ∈ T.toList, s.p = p ∧ s.q = q ∧ ∀ i j, Mem s.rel.br i j → Fast.Sem G w i j

def AGood (G : GA) (S : AStore) (m q : ℕ) (w : Chromogram) : Prop :=
  ∃ g ∈ S, g.1 = m ∧ ∃ a ∈ g.2, a.r = q ∧ ∀ i j, Mem a.rel.br i j → Fast.Sem G w i j

theorem agood_of_domA {G : GA} {S : AStore} {m q : ℕ} {f : ℕ → ℕ} {w : Chromogram}
    (h : domA S m q f = true) (hf : ∀ i j, (f i).testBit j = true → Fast.Sem G w i j) : AGood G S m q w := by
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at h
  obtain ⟨g, hg, hk, hag⟩ := mem_grp ha
  exact ⟨g, hg, hk, a, hag, Nat.eq_of_beq_eq_true h.1, fun i j hm => hf i j (inside_sound h.2 hm)⟩

theorem agood_of_hintA {G : GA} {S : AStore} {m idx q : ℕ} {f : ℕ → ℕ} {w : Chromogram}
    (h : hintA S m idx q f = true) (hf : ∀ i j, (f i).testBit j = true → Fast.Sem G w i j) : AGood G S m q w := by
  unfold hintA at h
  split at h
  · rename_i a hn
    simp only [Bool.and_eq_true] at h
    obtain ⟨g, hg, hk, hag⟩ := mem_grp (mem_of_nth hn)
    exact ⟨g, hg, hk, a, hag, Nat.eq_of_beq_eq_true h.1, fun i j hm => hf i j (inside_sound h.2 hm)⟩
  · exact absurd h (by decide)

section
variable {W : Edges} {G : Color → ST} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ} {T : CT} {S : AStore}

theorem sem_brS {x y : Color} {t : GramSymbol} {w1 : Chromogram} (hx : Brk x) (hy : Brk y) (hp : PopOK t x y)
    {R : ST} (hR : ∀ i j, Mem R.br i j → Fast.Sem (toGA G) w1 i j)
    {i j : ℕ} (hij : (brS G x y R i).testBit j = true) : Fast.Sem (toGA G) (.push :: w1 ++ [t]) i j := by
  unfold brS at hij
  rw [Nat.testBit_or, Bool.or_eq_true] at hij
  rcases hij with h | h
  · obtain ⟨k, l, h1, h2, h3⟩ := mem_comp3 h
    exact Fast.sem_wrap hx hy hp h1 (hR _ _ h2) h3
  · obtain ⟨k, l, h1, h2, h3⟩ := mem_comp3 h
    exact Fast.sem_wrap (brk_oth hx) (brk_oth hy) (popOK_oth hx hy hp) h1 (hR _ _ h2) h3

theorem sem_brE {x y : Color} {t : GramSymbol} (hx : Brk x) (hy : Brk y) (hp : PopOK t x y)
    {i j : ℕ} (hij : (brE G x y i).testBit j = true) :
    Fast.Sem (toGA G) (.push :: ([] : Chromogram) ++ [t]) i j := by
  unfold brE at hij
  rw [Nat.testBit_or, Bool.or_eq_true] at hij
  have s0 : ∀ a, Fast.Sem (toGA G) [] a a := fun a => ⟨[], MS.nil, rfl⟩
  rcases hij with h | h
  · obtain ⟨k, h1, h3⟩ := mem_comp2 h
    exact Fast.sem_wrap hx hy hp h1 (s0 k) h3
  · obtain ⟨k, h1, h3⟩ := mem_comp2 h
    exact Fast.sem_wrap (brk_oth hx) (brk_oth hy) (popOK_oth hx hy hp) h1 (s0 k) h3

theorem item_of_mem (h : Check W G Ws Wf Gs Gf T S) {s : CItem} (hs : s ∈ T.toList) :
    ckB W G S s = true ∧ ckC T S s = true ∧ ckF Ws Wf Gs Gf s = true := by
  have k := CT.all_iff.1 h.h3 s hs
  unfold ckItem at k
  simp only [Bool.and_eq_true] at k
  exact ⟨k.1.1, k.1.2, k.2⟩

theorem good_step (h : Check W G Ws Wf Gs Gf T S) {p m q : ℕ} {w wa : Chromogram}
    (h1 : (p = m ∧ w = []) ∨ CGood (toGA G) T p m w) (h2 : AGood (toGA G) S m q wa) :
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

theorem sound (h : Check W G Ws Wf Gs Gf T S) {et : List Color} {w : Chromogram} (hm : MS et w) :
    ∀ p q, et ≠ [] → Run W p et q → CGood (toGA G) T p q w := by
  induction hm with
  | nil => intro p q hne; exact absurd rfl hne
  | @skip et w hm ih =>
    intro p q _ hr
    obtain ⟨m, hr1, hr2⟩ := (run_append _ _ _ _).1 hr
    have hr2 := run_single.1 hr2
    have hat : AGood (toGA G) S m q [.skip] := by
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
    have hat : AGood (toGA G) S m q (.push :: w1 ++ [t]) := by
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
    have key : CGood (toGA G) T p q (w ++ (.push :: w1 ++ [t])) := by
      refine good_step h ?_ hat
      by_cases he : et = []
      · subst he; exact Or.inl ⟨hr1, hm.nil_of_nil rfl⟩
      · exact Or.inr (ih p m he hr1)
    simpa using key

/-- **Certificate soundness (sparse version).** -/
theorem cert_sound (h : Check W G Ws Wf Gs Gf T S) {et : List Color} {p : ℕ} (hp : p ∈ Ws)
    (hr : Run W p et Wf) {w : Chromogram} (hm : matchg [] et w) :
    ∃ et', matchg [] et' w ∧ ∃ i ∈ Gs, RunG (toGA G) i et' Gf := by
  have hne : et ≠ [] := by
    rintro rfl
    have e : p = Wf := hr
    have k := List.all_eq_true.1 h.h0 p hp
    rw [e, Nat.beq_refl] at k; exact absurd k (by decide)
  obtain ⟨s, hs, hsp, hsq, hsem⟩ := sound h ((matchg_iff_MS et w).1 hm) _ _ hne hr
  have k := (item_of_mem h hs).2.2
  unfold ckF at k
  have hp' : (Ws.any fun q => Nat.beq q s.p) = true := List.any_eq_true.2 ⟨p, hp, hsp ▸ Nat.beq_refl _⟩
  simp only [hp', hsq, Nat.beq_refl, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true] at k
  obtain ⟨a, ha, ⟨i, hi, hia⟩, hf⟩ := k
  have hia := Nat.eq_of_beq_eq_true hia
  obtain ⟨et', ms, r⟩ := hsem a.1 Gf (ST.mem_of_mem_rows ha (testBit_mk.1 hf))
  exact ⟨et', (matchg_iff_MS et' w).2 ms, a.1, hia ▸ hi, r⟩

end

end FourColor.Sym.Sparse

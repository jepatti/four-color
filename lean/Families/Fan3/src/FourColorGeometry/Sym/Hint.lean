import FourColorGeometry.Sym.Fast

/-!
# Certificate soundness with hints (for large certificates)

Same statement as `Fast.lean`. Differences, all for kernel speed and memory:
* the closed store is a binary tree `CT`; every item carries hints naming (by tree path / list position) the
  stored summary that dominates each relation computed from it, so nothing is searched;
* relations are still rows `(i, mask)`, but composition walks the set bits of a mask (`orSel`) against the
  right operand packed as one `N × N` bit matrix (`toMat`), and containment is one `Nat` operation;
* all pairs are only claimed for columns `j < N`.
Hints are untrusted: a wrong hint makes a check fail, never pass wrongly.
-/

namespace FourColor.Sym.Hint

open FourColor Color FourColor.Sym FourColor.Sym.Fast

/-- pack a relation into one number: bit `i * N + j` for the pair `(i, j)`, `j < N` -/
def toMat (N : ℕ) : BRel → ℕ
  | [] => 0
  | e :: R => ((e.2 % 2 ^ N) <<< (e.1 * N)) ||| toMat N R

theorem toMat_back {N k j : ℕ} (hj : j < N) : ∀ {R : BRel}, (toMat N R).testBit (k * N + j) = true → Mem R k j
  | [] => by simp [toMat]
  | e :: R => by
    unfold toMat
    rw [Nat.testBit_or, Bool.or_eq_true]
    rintro (h | h)
    · rw [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hk : e.1 = k := by
        rcases Nat.lt_trichotomy e.1 k with hlt | heq | hgt
        · have : (e.1 + 1) * N ≤ k * N := Nat.mul_le_mul_right N hlt
          rw [Nat.add_mul] at this; omega
        · exact heq
        · have : (k + 1) * N ≤ e.1 * N := Nat.mul_le_mul_right N hgt
          rw [Nat.add_mul] at this; omega
      subst hk
      have : e.1 * N + j - e.1 * N = j := by omega
      rw [this] at h3
      exact ⟨e, List.mem_cons_self, rfl, h3⟩
    · obtain ⟨e', he', h'⟩ := toMat_back hj (R := R) h
      exact ⟨e', List.mem_cons_of_mem _ he', h'⟩

theorem toMat_fwd {N k j : ℕ} (hj : j < N) : ∀ {R : BRel}, Mem R k j → (toMat N R).testBit (k * N + j) = true
  | [] => by rintro ⟨e, he, -⟩; simp at he
  | e :: R => by
    rintro ⟨e', he', rfl, h⟩
    unfold toMat
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 he' with rfl | he'
    · left
      rw [Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      have : e'.1 * N + j - e'.1 * N = j := by omega
      rw [this]
      simp [hj, h]
    · right; exact toMat_fwd hj ⟨e', he', rfl, h⟩

/-- a relation whose rows also list their columns: `(i, mask, cols)`. The list is a hint for walking the set
bits of the mask (every listed column is re-checked against the mask). -/
abbrev LRel := List (ℕ × ℕ × List ℕ)

def rows (A : LRel) : BRel := A.map fun a => (a.1, a.2.1)

/-- union of the rows `k` of the matrix `B` over the listed columns `k < N` that are set in `m0` -/
def orL (N B m0 : ℕ) : List ℕ → ℕ
  | [] => 0
  | k :: ks =>
    if (Nat.blt k N && m0.testBit k) = true then ((B >>> (k * N)) % 2 ^ N) ||| orL N B m0 ks
    else orL N B m0 ks

theorem orL_sound {N B m0 j : ℕ} : ∀ (ks : List ℕ), (orL N B m0 ks).testBit j = true →
    ∃ k, k < N ∧ m0.testBit k = true ∧ j < N ∧ B.testBit (k * N + j) = true
  | [] => by simp [orL]
  | k :: ks => by
    unfold orL
    split
    · rename_i hg
      rw [Nat.testBit_or, Bool.or_eq_true]
      rintro (h | h)
      · rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h hg
        have hk : k < N := by
          have := hg.1; rw [Nat.blt_eq] at this; exact this
        exact ⟨_, hk, hg.2, h.1, h.2⟩
      · exact orL_sound ks h
    · exact orL_sound ks

/-- relation composition against a packed right operand; empty rows dropped -/
def compL (N : ℕ) (A : LRel) (Bm : ℕ) : BRel :=
  A.filterMap fun a => if orL N Bm a.2.1 a.2.2 = 0 then none else some (a.1, orL N Bm a.2.1 a.2.2)

theorem mem_compL {N : ℕ} {A : LRel} {B : BRel} {i j : ℕ} (h : Mem (compL N A (toMat N B)) i j) :
    ∃ k, k < N ∧ j < N ∧ Mem (rows A) i k ∧ Mem B k j := by
  obtain ⟨e, he, rfl, hj⟩ := h
  obtain ⟨a, ha, h⟩ := List.mem_filterMap.1 he
  by_cases h0 : orL N (toMat N B) a.2.1 a.2.2 = 0
  · simp [h0] at h
  · simp only [h0, ite_false, Option.some.injEq] at h
    subst h
    obtain ⟨k, hk, h1, hjN, h2⟩ := orL_sound _ hj
    exact ⟨k, hk, hjN, ⟨(a.1, a.2.1), List.mem_map.2 ⟨a, ha, rfl⟩, rfl, h1⟩, toMat_back hjN h2⟩

/-- containment of packed relations -/
def subMat (a r : ℕ) : Bool := Nat.beq (a ||| r) r

def subM (N : ℕ) (σ R : BRel) : Bool := subMat (toMat N σ) (toMat N R)

theorem subM_sound {N : ℕ} {σ R : BRel} (h : subM N σ R = true) {i j : ℕ} (hj : j < N) (hm : Mem σ i j) :
    Mem R i j := by
  have h1 := Nat.eq_of_beq_eq_true h
  have h2 := toMat_fwd (N := N) hj hm
  apply toMat_back hj
  rw [← h1, Nat.testBit_or, h2]; rfl

/-! ### Stores -/

/-- a closed summary with its hints: `hc` for the concatenations (one tree path per atom of the group at `q`),
`hb` for the brackets (`(p0, x, y, p3, position in the atom group of p0)`) -/
structure CItem where
  p : ℕ
  q : ℕ
  rel : LRel
  hc : List ℕ
  hb : List (ℕ × Color × Color × ℕ × ℕ)

/-- an atom summary ending at `r` (its start state is the key of its group), with the tree path of the
closed summary that dominates it -/
structure AItem where
  r : ℕ
  rel : BRel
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

/-- the atom group with the given start state -/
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

def ceq : Color → Color → Bool
  | c0, c0 => true
  | c1, c1 => true
  | c2, c2 => true
  | c3, c3 => true
  | _, _ => false

def findHint : List (ℕ × Color × Color × ℕ × ℕ) → ℕ → Color → Color → ℕ → ℕ
  | [], _, _, _, _ => 0
  | h :: hs, p0, x, y, p3 =>
    if (Nat.beq h.1 p0 && ceq h.2.1 x && ceq h.2.2.1 y && Nat.beq h.2.2.2.1 p3) = true then h.2.2.2.2
    else findHint hs p0 x y p3

def allZip (f : AItem → ℕ → Bool) : List AItem → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, k :: ks => f a k && allZip f as ks

theorem allZip_sound {f : AItem → ℕ → Bool} : ∀ {as : List AItem} {ks : List ℕ}, allZip f as ks = true →
    ∀ a ∈ as, ∃ k, f a k = true
  | [], _ => by simp
  | _ :: _, [] => by simp [allZip]
  | a :: as, k :: ks => by
    simp only [allZip, Bool.and_eq_true]
    rintro ⟨h1, h2⟩ a' ha'
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact ⟨k, h1⟩
    · exact allZip_sound h2 a' ha'

/-! ### The checks -/

/-- bracket pair around `R` -/
def brS (N : ℕ) (Gl : Color → LRel) (GM : Color → ℕ) (x y : Color) (R : LRel) : BRel :=
  compL N (Gl x) (toMat N (compL N R (GM y))) ++ compL N (Gl (oth x)) (toMat N (compL N R (GM (oth y))))

/-- bracket pair around nothing -/
def brE (N : ℕ) (Gl : Color → LRel) (GM : Color → ℕ) (x y : Color) : BRel :=
  compL N (Gl x) (GM y) ++ compL N (Gl (oth x)) (GM (oth y))

/-- some atom of the group `key` ending at `r` is contained in `R` (search; used for the few base rules) -/
def domA (N : ℕ) (S : AStore) (key r : ℕ) (R : BRel) : Bool :=
  (grp S key).any fun a => Nat.beq a.r r && subM N a.rel R

/-- the hinted atom of the group `key` ends at `r` and is contained in `R` -/
def hintA (N : ℕ) (S : AStore) (key idx r : ℕ) (R : BRel) : Bool :=
  match nth (grp S key) idx with
  | some a => Nat.beq a.r r && subM N a.rel R
  | none => false

/-- the closed summary `σ` sits at `(p, q)` and is contained in `R` -/
def domC (N : ℕ) (σ : CItem) (p q : ℕ) (R : BRel) : Bool :=
  Nat.beq σ.p p && (Nat.beq σ.q q && subM N (rows σ.rel) R)

def ckA (N : ℕ) (W : Edges) (Gl : Color → LRel) (S : AStore) : Bool :=
  W.all fun e => !isC1 e.2.1 || domA N S e.1 e.2.2 (rows (Gl c1))

def ckE (N : ℕ) (W : Edges) (G : Color → LRel) (GM : Color → ℕ) (S : AStore) (e : ℕ × Color × ℕ) : Bool :=
  W.all fun f => !(Nat.beq e.2.2 f.1) || isC1 e.2.1 || isC1 f.2.1 ||
    domA N S e.1 f.2.2 (brE N G GM e.2.1 f.2.1)

def ckB (N : ℕ) (W : Edges) (G : Color → LRel) (GM : Color → ℕ) (S : AStore) (s : CItem) : Bool :=
  W.all fun e => !(Nat.beq e.2.2 s.p) || isC1 e.2.1 || W.all fun f => !(Nat.beq s.q f.1) || isC1 f.2.1 ||
    hintA N S e.1 (findHint s.hb e.1 e.2.1 f.2.1 f.2.2) f.2.2 (brS N G GM e.2.1 f.2.1 s.rel)

def ckD (N : ℕ) (T : CT) (S : AStore) : Bool :=
  S.all fun g => g.2.all fun a => domC N (T.get a.h) g.1 a.r a.rel

def ckC (N : ℕ) (T : CT) (S : AStore) (s : CItem) : Bool :=
  S.all fun g => !(Nat.beq g.1 s.q) ||
    allZip (fun a k => domC N (T.get k) s.p a.r (compL N s.rel (toMat N a.rel))) g.2 s.hc

def ckF (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (s : CItem) : Bool :=
  !(Ws.any fun p => Nat.beq p s.p) || !(Nat.beq s.q Wf) ||
    s.rel.any fun a => (Gs.any fun i => Nat.beq i a.1) && a.2.1.testBit Gf

/-- everything checked per closed summary -/
def ckItem (N : ℕ) (W : Edges) (G : Color → LRel) (GM : Color → ℕ) (T : CT) (S : AStore) (Ws : List ℕ) (Wf : ℕ)
    (Gs : List ℕ) (Gf : ℕ) (s : CItem) : Bool :=
  ckB N W G GM S s && ckC N T S s && ckF Ws Wf Gs Gf s

/-- the automaton read off the row lists -/
def toGA (Gl : Color → LRel) : GA := fun c => rows (Gl c)

structure Check (N : ℕ) (W : Edges) (G : Color → LRel) (GM : Color → ℕ) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ)
    (T : CT) (S : AStore) : Prop where
  hN : Nat.blt Gf N = true
  hGM : ∀ c, GM c = toMat N (rows (G c))
  h0 : (Ws.all fun p => !(Nat.beq p Wf)) = true
  h1 : ckA N W G S = true
  h2 : W.all (ckE N W G GM S) = true
  h3 : T.all (ckItem N W G GM T S Ws Wf Gs Gf) = true
  h4 : ckD N T S = true

def CGood (N : ℕ) (G : GA) (T : CT) (p q : ℕ) (w : Chromogram) : Prop :=
  ∃ s ∈ T.toList, s.p = p ∧ s.q = q ∧ ∀ i j, j < N → Mem (rows s.rel) i j → Fast.Sem G w i j

def AGood (N : ℕ) (G : GA) (S : AStore) (m q : ℕ) (w : Chromogram) : Prop :=
  ∃ g ∈ S, g.1 = m ∧ ∃ a ∈ g.2, a.r = q ∧ ∀ i j, j < N → Mem a.rel i j → Fast.Sem G w i j

theorem agood_of_domA {N : ℕ} {G : GA} {S : AStore} {m q : ℕ} {R : BRel} {w : Chromogram}
    (h : domA N S m q R = true) (hR : ∀ i j, j < N → Mem R i j → Fast.Sem G w i j) : AGood N G S m q w := by
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at h
  obtain ⟨g, hg, hk, hag⟩ := mem_grp ha
  exact ⟨g, hg, hk, a, hag, Nat.eq_of_beq_eq_true h.1, fun i j hj hm => hR i j hj (subM_sound h.2 hj hm)⟩

theorem agood_of_hintA {N : ℕ} {G : GA} {S : AStore} {m idx q : ℕ} {R : BRel} {w : Chromogram}
    (h : hintA N S m idx q R = true) (hR : ∀ i j, j < N → Mem R i j → Fast.Sem G w i j) : AGood N G S m q w := by
  unfold hintA at h
  split at h
  · rename_i a hn
    simp only [Bool.and_eq_true] at h
    obtain ⟨g, hg, hk, hag⟩ := mem_grp (mem_of_nth hn)
    exact ⟨g, hg, hk, a, hag, Nat.eq_of_beq_eq_true h.1, fun i j hj hm => hR i j hj (subM_sound h.2 hj hm)⟩
  · exact absurd h (by decide)

theorem cgood_of_domC {N : ℕ} {G : GA} {T : CT} {k p q : ℕ} {R : BRel} {w : Chromogram}
    (h : domC N (T.get k) p q R = true) (hR : ∀ i j, j < N → Mem R i j → Fast.Sem G w i j) : CGood N G T p q w := by
  unfold domC at h
  simp only [Bool.and_eq_true] at h
  exact ⟨T.get k, T.get_mem k, Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1,
    fun i j hj hm => hR i j hj (subM_sound h.2.2 hj hm)⟩

section
variable {N : ℕ} {W : Edges} {Gl : Color → LRel} {GM : Color → ℕ} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ}
  {T : CT} {S : AStore}

theorem sem_brS (hGM : ∀ c, GM c = toMat N (rows (Gl c))) {x y : Color} {t : GramSymbol} {w1 : Chromogram}
    (hx : Brk x) (hy : Brk y) (hp : PopOK t x y) {R : LRel}
    (hR : ∀ i j, j < N → Mem (rows R) i j → Fast.Sem (toGA Gl) w1 i j)
    {i j : ℕ} (hij : Mem (brS N Gl GM x y R) i j) : Fast.Sem (toGA Gl) (.push :: w1 ++ [t]) i j := by
  unfold brS at hij
  rw [hGM, hGM] at hij
  rcases mem_append.1 hij with h | h
  · obtain ⟨k, -, -, h1, h23⟩ := mem_compL h
    obtain ⟨l, hl, -, h2, h3⟩ := mem_compL h23
    exact Fast.sem_wrap hx hy hp h1 (hR _ _ hl h2) h3
  · obtain ⟨k, -, -, h1, h23⟩ := mem_compL h
    obtain ⟨l, hl, -, h2, h3⟩ := mem_compL h23
    exact Fast.sem_wrap (brk_oth hx) (brk_oth hy) (popOK_oth hx hy hp) h1 (hR _ _ hl h2) h3

theorem sem_brE (hGM : ∀ c, GM c = toMat N (rows (Gl c))) {x y : Color} {t : GramSymbol}
    (hx : Brk x) (hy : Brk y) (hp : PopOK t x y)
    {i j : ℕ} (hij : Mem (brE N Gl GM x y) i j) : Fast.Sem (toGA Gl) (.push :: ([] : Chromogram) ++ [t]) i j := by
  unfold brE at hij
  rw [hGM, hGM] at hij
  have s0 : ∀ a, Fast.Sem (toGA Gl) [] a a := fun a => ⟨[], MS.nil, rfl⟩
  rcases mem_append.1 hij with h | h
  · obtain ⟨k, -, -, h1, h3⟩ := mem_compL h
    exact Fast.sem_wrap hx hy hp h1 (s0 k) h3
  · obtain ⟨k, -, -, h1, h3⟩ := mem_compL h
    exact Fast.sem_wrap (brk_oth hx) (brk_oth hy) (popOK_oth hx hy hp) h1 (s0 k) h3

theorem item_of_mem (h : Check N W Gl GM Ws Wf Gs Gf T S) {s : CItem} (hs : s ∈ T.toList) :
    ckB N W Gl GM S s = true ∧ ckC N T S s = true ∧ ckF Ws Wf Gs Gf s = true := by
  have k := CT.all_iff.1 h.h3 s hs
  unfold ckItem at k
  simp only [Bool.and_eq_true] at k
  exact ⟨k.1.1, k.1.2, k.2⟩

theorem good_step (h : Check N W Gl GM Ws Wf Gs Gf T S) {p m q : ℕ} {w wa : Chromogram}
    (h1 : (p = m ∧ w = []) ∨ CGood N (toGA Gl) T p m w) (h2 : AGood N (toGA Gl) S m q wa) : CGood N (toGA Gl) T p q (w ++ wa) := by
  obtain ⟨g, hg, hgm, a, ha, haq, has⟩ := h2
  subst hgm; subst haq
  rcases h1 with ⟨hpm, hw⟩ | ⟨s, hs, hsp, hsq, hRs⟩
  · subst hpm; subst hw
    have k := List.all_eq_true.1 (List.all_eq_true.1 h.h4 g hg) a ha
    exact cgood_of_domC k (by simpa using has)
  · subst hsp
    have k := List.all_eq_true.1 (item_of_mem h hs).2.1 g hg
    rw [← hsq] at k
    simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at k
    obtain ⟨kk, hk⟩ := allZip_sound k a ha
    refine cgood_of_domC hk ?_
    intro i j hj hij
    obtain ⟨l, hl, -, h1, h2⟩ := mem_compL hij
    exact (hRs _ _ hl h1).append (has _ _ hj h2)

theorem sound (h : Check N W Gl GM Ws Wf Gs Gf T S) {et : List Color} {w : Chromogram} (hm : MS et w) :
    ∀ p q, et ≠ [] → Run W p et q → CGood N (toGA Gl) T p q w := by
  induction hm with
  | nil => intro p q hne; exact absurd rfl hne
  | @skip et w hm ih =>
    intro p q _ hr
    obtain ⟨m, hr1, hr2⟩ := (run_append _ _ _ _).1 hr
    have hr2 := run_single.1 hr2
    have hat : AGood N (toGA Gl) S m q [.skip] := by
      have k := List.all_eq_true.1 h.h1 _ hr2
      have k : domA N S m q (rows (Gl c1)) = true := by simpa [isC1] using k
      refine agood_of_domA k ?_
      intro i j _ hij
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
    have hat : AGood N (toGA Gl) S m q (.push :: w1 ++ [t]) := by
      by_cases he : et1 = []
      · subst he
        have hw1 := hm1.nil_of_nil rfl
        have hmm : m1 = m2 := hr2
        subst hmm; subst hw1
        have k := List.all_eq_true.1 (List.all_eq_true.1 h.h2 _ hrx) _ hry
        have k : domA N S m q (brE N Gl GM x y) = true := by simpa [Nat.beq_refl, hx1, hy1] using k
        exact agood_of_domA k (fun i j _ hij => sem_brE h.hGM hx hy hp hij)
      · obtain ⟨s, hs, rfl, rfl, hRs⟩ := ih1 m1 m2 he hr2
        have k := List.all_eq_true.1 (item_of_mem h hs).1 _ hrx
        dsimp only at k
        simp only [Nat.beq_refl, hx1, Bool.not_true, Bool.false_or, Bool.or_false] at k
        have k := List.all_eq_true.1 k _ hry
        dsimp only at k
        simp only [Nat.beq_refl, hy1, Bool.not_true, Bool.false_or, Bool.or_false] at k
        exact agood_of_hintA k (fun i j _ hij => sem_brS h.hGM hx hy hp hRs hij)
    have key : CGood N (toGA Gl) T p q (w ++ (.push :: w1 ++ [t])) := by
      refine good_step h ?_ hat
      by_cases he : et = []
      · subst he; exact Or.inl ⟨hr1, hm.nil_of_nil rfl⟩
      · exact Or.inr (ih p m he hr1)
    simpa using key

/-- **Certificate soundness (hinted version).** -/
theorem cert_sound (h : Check N W Gl GM Ws Wf Gs Gf T S) {et : List Color} {p : ℕ} (hp : p ∈ Ws)
    (hr : Run W p et Wf) {w : Chromogram} (hm : matchg [] et w) :
    ∃ et', matchg [] et' w ∧ ∃ i ∈ Gs, RunG (toGA Gl) i et' Gf := by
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
  have hGf : Gf < N := by have := h.hN; rw [Nat.blt_eq] at this; exact this
  obtain ⟨et', ms, r⟩ := hsem a.1 Gf hGf ⟨(a.1, a.2.1), List.mem_map.2 ⟨a, ha, rfl⟩, rfl, hf⟩
  exact ⟨et', (matchg_iff_MS et' w).2 ms, a.1, hia ▸ hi, r⟩

end

end FourColor.Sym.Hint

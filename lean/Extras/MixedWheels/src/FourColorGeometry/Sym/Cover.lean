import FourColorGeometry.Sym.Hint

/-!
# Certificate soundness with cover hints (fastest version)

Same theorem as `Hint.lean`. Every summary also stores its relation packed as one number (`mat`, checked once
against the row list), and every concatenation check is answered by a "cover" hint: for each row `i` of the
dominating closed summary, a few columns `k` of row `i` of the left factor whose rows in the right factor together
contain the needed row. The kernel then never composes two relations in full for a concatenation.
Hints are untrusted: a wrong one makes a check fail.
-/

namespace FourColor.Sym.Cover

open FourColor Color FourColor.Sym FourColor.Sym.Fast
open FourColor.Sym.Hint (toMat toMat_back toMat_fwd LRel rows compL mem_compL subMat toGA)

/-- a closed summary with its hints: `hc` for the concatenations (one tree path per atom of the group at `q`),
`hb` for the brackets (`(p0, x, y, p3, position in the atom group of p0)`) -/
structure CItem where
  p : ℕ
  q : ℕ
  rel : LRel
  mat : ℕ
  hc : List ℕ
  cv : List ℕ
  hb : List (ℕ × Color × Color × ℕ × ℕ)

/-- an atom summary ending at `r` (its start state is the key of its group), with the tree path of the
closed summary that dominates it -/
structure AItem where
  r : ℕ
  rel : BRel
  mat : ℕ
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

def allZip (f : AItem → ℕ → ℕ → Bool) : List AItem → List ℕ → List ℕ → Bool
  | [], _, _ => true
  | _ :: _, [], _ => false
  | _ :: _, _ :: _, [] => false
  | a :: as, k :: ks, c :: cs => f a k c && allZip f as ks cs

theorem allZip_sound {f : AItem → ℕ → ℕ → Bool} : ∀ {as : List AItem} {ks cs : List ℕ},
    allZip f as ks cs = true → ∀ a ∈ as, ∃ k c, f a k c = true
  | [], _, _ => by simp
  | _ :: _, [], _ => by simp [allZip]
  | _ :: _, _ :: _, [] => by simp [allZip]
  | a :: as, k :: ks, c :: cs => by
    simp only [allZip, Bool.and_eq_true]
    rintro ⟨h1, h2⟩ a' ha'
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact ⟨k, c, h1⟩
    · exact allZip_sound h2 a' ha'

theorem subMat_sound {x y j : ℕ} (h : subMat x y = true) (hx : x.testBit j = true) : y.testBit j = true := by
  have h1 := Nat.eq_of_beq_eq_true h
  rw [← h1, Nat.testBit_or, hx]; rfl

/-! ### Cover hints for concatenation -/

/-- OR of the rows `k` of `amat` for the `c` listed columns `k` (fields of width `b` in `h`) that are set in `si` -/
def accK (N b si amat : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | c + 1, h =>
    (if (Nat.blt (h % 2 ^ b) N && si.testBit (h % 2 ^ b)) = true then (amat >>> ((h % 2 ^ b) * N)) % 2 ^ N
     else 0) ||| accK N b si amat c (h >>> b)

theorem accK_sound {N b si amat j : ℕ} : ∀ (c h : ℕ), (accK N b si amat c h).testBit j = true →
    ∃ k, k < N ∧ si.testBit k = true ∧ j < N ∧ amat.testBit (k * N + j) = true
  | 0, _ => by simp [accK]
  | c + 1, h => by
    unfold accK
    rw [Nat.testBit_or, Bool.or_eq_true]
    rintro (hh | hh)
    · split at hh
      · rename_i hg
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hh
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh hg
        have hk : h % 2 ^ b < N := by have := hg.1; rw [Nat.blt_eq] at this; exact this
        exact ⟨_, hk, hg.2, hh.1, hh.2⟩
      · simp at hh
    · exact accK_sound c _ hh

/-- every row `(i, m)` of `σ` is covered: `m` lies inside the OR of rows `k` of `amat` over hinted columns `k` of
row `i` of `smat`. Hint layout per row: a count field, then that many column fields, all of width `b`. -/
def covOK (N b smat amat : ℕ) : BRel → ℕ → Bool
  | [], _ => true
  | r :: rs, h =>
    subMat r.2 (accK N b ((smat >>> (r.1 * N)) % 2 ^ N) amat (h % 2 ^ b) (h >>> b)) &&
      covOK N b smat amat rs ((h >>> b) >>> ((h % 2 ^ b) * b))

theorem covOK_sound {N b smat amat : ℕ} : ∀ {σ : BRel} {h : ℕ}, covOK N b smat amat σ h = true →
    ∀ i j, Mem σ i j → ∃ k, k < N ∧ j < N ∧ smat.testBit (i * N + k) = true ∧ amat.testBit (k * N + j) = true
  | [], _, _ => by rintro i j ⟨e, he, -⟩; simp at he
  | r :: rs, h, hc => by
    unfold covOK at hc
    simp only [Bool.and_eq_true] at hc
    rintro i j ⟨e, he, rfl, hj⟩
    rcases List.mem_cons.1 he with rfl | he
    · obtain ⟨k, hk, hs, hjN, ha⟩ := accK_sound _ _ (subMat_sound hc.1 hj)
      rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      exact ⟨k, hk, hjN, hs.2, ha⟩
    · exact covOK_sound hc.2 _ _ ⟨e, he, rfl, hj⟩

/-! ### The checks -/

/-- bracket pair around `R` -/
def brS (N : ℕ) (Gl : Color → LRel) (GM : Color → ℕ) (x y : Color) (R : LRel) : BRel :=
  compL N (Gl x) (toMat N (compL N R (GM y))) ++ compL N (Gl (oth x)) (toMat N (compL N R (GM (oth y))))

/-- bracket pair around nothing -/
def brE (N : ℕ) (Gl : Color → LRel) (GM : Color → ℕ) (x y : Color) : BRel :=
  compL N (Gl x) (GM y) ++ compL N (Gl (oth x)) (GM (oth y))

def domA (N : ℕ) (S : AStore) (key r : ℕ) (R : BRel) : Bool :=
  (grp S key).any fun a => Nat.beq a.r r && subMat a.mat (toMat N R)

def hintA (N : ℕ) (S : AStore) (key idx r : ℕ) (R : BRel) : Bool :=
  match nth (grp S key) idx with
  | some a => Nat.beq a.r r && subMat a.mat (toMat N R)
  | none => false

def ckA (N : ℕ) (W : Edges) (Gl : Color → LRel) (S : AStore) : Bool :=
  W.all fun e => !isC1 e.2.1 || domA N S e.1 e.2.2 (rows (Gl c1))

def ckE (N : ℕ) (W : Edges) (G : Color → LRel) (GM : Color → ℕ) (S : AStore) (e : ℕ × Color × ℕ) : Bool :=
  W.all fun f => !(Nat.beq e.2.2 f.1) || isC1 e.2.1 || isC1 f.2.1 ||
    domA N S e.1 f.2.2 (brE N G GM e.2.1 f.2.1)

def ckB (N : ℕ) (W : Edges) (G : Color → LRel) (GM : Color → ℕ) (S : AStore) (s : CItem) : Bool :=
  W.all fun e => !(Nat.beq e.2.2 s.p) || isC1 e.2.1 || W.all fun f => !(Nat.beq s.q f.1) || isC1 f.2.1 ||
    hintA N S e.1 (findHint s.hb e.1 e.2.1 f.2.1 f.2.2) f.2.2 (brS N G GM e.2.1 f.2.1 s.rel)

/-- every atom has a correct packed matrix and is dominated by the hinted closed summary -/
def ckD (N : ℕ) (T : CT) (S : AStore) : Bool :=
  S.all fun g => g.2.all fun a => Nat.beq a.mat (toMat N a.rel) &&
    (Nat.beq (T.get a.h).p g.1 && (Nat.beq (T.get a.h).q a.r && subMat (T.get a.h).mat a.mat))

/-- concatenation with every atom of the group at `s.q`, by cover hints -/
def ckC (N b : ℕ) (T : CT) (S : AStore) (s : CItem) : Bool :=
  S.all fun g => !(Nat.beq g.1 s.q) ||
    allZip (fun a k c => Nat.beq (T.get k).p s.p && (Nat.beq (T.get k).q a.r &&
      covOK N b s.mat a.mat (rows (T.get k).rel) c)) g.2 s.hc s.cv

def ckF (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (s : CItem) : Bool :=
  !(Ws.any fun p => Nat.beq p s.p) || !(Nat.beq s.q Wf) ||
    s.rel.any fun a => (Gs.any fun i => Nat.beq i a.1) && a.2.1.testBit Gf

def ckItem (N b : ℕ) (W : Edges) (G : Color → LRel) (GM : Color → ℕ) (T : CT) (S : AStore) (Ws : List ℕ) (Wf : ℕ)
    (Gs : List ℕ) (Gf : ℕ) (s : CItem) : Bool :=
  Nat.beq s.mat (toMat N (rows s.rel)) && ckB N W G GM S s && ckC N b T S s && ckF Ws Wf Gs Gf s

structure Check (N b : ℕ) (W : Edges) (G : Color → LRel) (GM : Color → ℕ) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ)
    (Gf : ℕ) (T : CT) (S : AStore) : Prop where
  hN : Nat.blt Gf N = true
  hGM : ∀ c, GM c = toMat N (rows (G c))
  h0 : (Ws.all fun p => !(Nat.beq p Wf)) = true
  h1 : ckA N W G S = true
  h2 : W.all (ckE N W G GM S) = true
  h3 : T.all (ckItem N b W G GM T S Ws Wf Gs Gf) = true
  h4 : ckD N T S = true

def CGood (N : ℕ) (G : GA) (T : CT) (p q : ℕ) (w : Chromogram) : Prop :=
  ∃ s ∈ T.toList, s.p = p ∧ s.q = q ∧ ∀ i j, j < N → Mem (rows s.rel) i j → Fast.Sem G w i j

def AGood (N : ℕ) (G : GA) (S : AStore) (m q : ℕ) (w : Chromogram) : Prop :=
  ∃ g ∈ S, g.1 = m ∧ ∃ a ∈ g.2, a.r = q ∧ ∀ i j, j < N → Mem a.rel i j → Fast.Sem G w i j

/-- packed matrices of atoms are correct -/
def AMats (N : ℕ) (S : AStore) : Prop := ∀ g ∈ S, ∀ a ∈ g.2, a.mat = toMat N a.rel

/-- packed matrices of closed summaries are correct -/
def CMats (N : ℕ) (T : CT) : Prop := ∀ s ∈ T.toList, s.mat = toMat N (rows s.rel)

theorem sub_of_mats {N : ℕ} {A B : BRel} {x : ℕ} (hx : x = toMat N A) (h : subMat x (toMat N B) = true)
    {i j : ℕ} (hj : j < N) (hm : Mem A i j) : Mem B i j :=
  toMat_back hj (subMat_sound h (hx ▸ toMat_fwd hj hm))

theorem agood_of_domA {N : ℕ} {G : GA} {S : AStore} {m q : ℕ} {R : BRel} {w : Chromogram} (hS : AMats N S)
    (h : domA N S m q R = true) (hR : ∀ i j, j < N → Mem R i j → Fast.Sem G w i j) : AGood N G S m q w := by
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at h
  obtain ⟨g, hg, hk, hag⟩ := mem_grp ha
  exact ⟨g, hg, hk, a, hag, Nat.eq_of_beq_eq_true h.1,
    fun i j hj hm => hR i j hj (sub_of_mats (hS g hg a hag) h.2 hj hm)⟩

theorem agood_of_hintA {N : ℕ} {G : GA} {S : AStore} {m idx q : ℕ} {R : BRel} {w : Chromogram} (hS : AMats N S)
    (h : hintA N S m idx q R = true) (hR : ∀ i j, j < N → Mem R i j → Fast.Sem G w i j) : AGood N G S m q w := by
  unfold hintA at h
  split at h
  · rename_i a hn
    simp only [Bool.and_eq_true] at h
    obtain ⟨g, hg, hk, hag⟩ := mem_grp (mem_of_nth hn)
    exact ⟨g, hg, hk, a, hag, Nat.eq_of_beq_eq_true h.1,
      fun i j hj hm => hR i j hj (sub_of_mats (hS g hg a hag) h.2 hj hm)⟩
  · exact absurd h (by decide)

section
variable {N b : ℕ} {W : Edges} {Gl : Color → LRel} {GM : Color → ℕ} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ}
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

theorem item_of_mem (h : Check N b W Gl GM Ws Wf Gs Gf T S) {s : CItem} (hs : s ∈ T.toList) :
    s.mat = toMat N (rows s.rel) ∧ ckB N W Gl GM S s = true ∧ ckC N b T S s = true ∧ ckF Ws Wf Gs Gf s = true := by
  have k := CT.all_iff.1 h.h3 s hs
  unfold ckItem at k
  simp only [Bool.and_eq_true] at k
  exact ⟨Nat.eq_of_beq_eq_true k.1.1.1, k.1.1.2, k.1.2, k.2⟩

theorem amats (h : Check N b W Gl GM Ws Wf Gs Gf T S) : AMats N S := by
  intro g hg a ha
  have k := List.all_eq_true.1 (List.all_eq_true.1 h.h4 g hg) a ha
  simp only [Bool.and_eq_true] at k
  exact Nat.eq_of_beq_eq_true k.1

theorem good_step (h : Check N b W Gl GM Ws Wf Gs Gf T S) {p m q : ℕ} {w wa : Chromogram}
    (h1 : (p = m ∧ w = []) ∨ CGood N (toGA Gl) T p m w) (h2 : AGood N (toGA Gl) S m q wa) :
    CGood N (toGA Gl) T p q (w ++ wa) := by
  obtain ⟨g, hg, hgm, a, ha, haq, has⟩ := h2
  subst hgm; subst haq
  have hA := amats h g hg a ha
  rcases h1 with ⟨hpm, hw⟩ | ⟨s, hs, hsp, hsq, hRs⟩
  · subst hpm; subst hw
    have k := List.all_eq_true.1 (List.all_eq_true.1 h.h4 g hg) a ha
    simp only [Bool.and_eq_true] at k
    obtain ⟨-, k1, k2, k3⟩ := k
    have hσ := CT.get_mem T a.h
    refine ⟨_, hσ, Nat.eq_of_beq_eq_true k1, Nat.eq_of_beq_eq_true k2, ?_⟩
    intro i j hj hm
    have hm' : Mem a.rel i j := by
      have := (item_of_mem h hσ).1
      exact toMat_back hj (hA ▸ subMat_sound k3 (this ▸ toMat_fwd hj hm))
    simpa using has i j hj hm'
  · subst hsp
    have hsm := (item_of_mem h hs).1
    have k := List.all_eq_true.1 (item_of_mem h hs).2.2.1 g hg
    rw [← hsq] at k
    simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at k
    obtain ⟨kk, c, hk⟩ := allZip_sound k a ha
    simp only [Bool.and_eq_true] at hk
    obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨_, CT.get_mem T kk, Nat.eq_of_beq_eq_true k1, Nat.eq_of_beq_eq_true k2, ?_⟩
    intro i j hj hij
    obtain ⟨l, hl, -, hs1, ha1⟩ := covOK_sound k3 i j hij
    have m1 : Mem (rows s.rel) i l := toMat_back hl (hsm ▸ hs1)
    have m2 : Mem a.rel l j := toMat_back hj (hA ▸ ha1)
    exact (hRs _ _ hl m1).append (has _ _ hj m2)

theorem sound (h : Check N b W Gl GM Ws Wf Gs Gf T S) {et : List Color} {w : Chromogram} (hm : MS et w) :
    ∀ p q, et ≠ [] → Run W p et q → CGood N (toGA Gl) T p q w := by
  have hS := amats h
  induction hm with
  | nil => intro p q hne; exact absurd rfl hne
  | @skip et w hm ih =>
    intro p q _ hr
    obtain ⟨m, hr1, hr2⟩ := (run_append _ _ _ _).1 hr
    have hr2 := run_single.1 hr2
    have hat : AGood N (toGA Gl) S m q [.skip] := by
      have k := List.all_eq_true.1 h.h1 _ hr2
      have k : domA N S m q (rows (Gl c1)) = true := by simpa [isC1] using k
      refine agood_of_domA hS k ?_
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
        exact agood_of_domA hS k (fun i j _ hij => sem_brE h.hGM hx hy hp hij)
      · obtain ⟨s, hs, rfl, rfl, hRs⟩ := ih1 m1 m2 he hr2
        have k := List.all_eq_true.1 (item_of_mem h hs).2.1 _ hrx
        dsimp only at k
        simp only [Nat.beq_refl, hx1, Bool.not_true, Bool.false_or, Bool.or_false] at k
        have k := List.all_eq_true.1 k _ hry
        dsimp only at k
        simp only [Nat.beq_refl, hy1, Bool.not_true, Bool.false_or, Bool.or_false] at k
        exact agood_of_hintA hS k (fun i j _ hij => sem_brS h.hGM hx hy hp hRs hij)
    have key : CGood N (toGA Gl) T p q (w ++ (.push :: w1 ++ [t])) := by
      refine good_step h ?_ hat
      by_cases he : et = []
      · subst he; exact Or.inl ⟨hr1, hm.nil_of_nil rfl⟩
      · exact Or.inr (ih p m he hr1)
    simpa using key

/-- **Certificate soundness (cover-hint version).** -/
theorem cert_sound (h : Check N b W Gl GM Ws Wf Gs Gf T S) {et : List Color} {p : ℕ} (hp : p ∈ Ws)
    (hr : Run W p et Wf) {w : Chromogram} (hm : matchg [] et w) :
    ∃ et', matchg [] et' w ∧ ∃ i ∈ Gs, RunG (toGA Gl) i et' Gf := by
  have hne : et ≠ [] := by
    rintro rfl
    have e : p = Wf := hr
    have k := List.all_eq_true.1 h.h0 p hp
    rw [e, Nat.beq_refl] at k; exact absurd k (by decide)
  obtain ⟨s, hs, hsp, hsq, hsem⟩ := sound h ((matchg_iff_MS et w).1 hm) _ _ hne hr
  have k := (item_of_mem h hs).2.2.2
  unfold ckF at k
  have hp' : (Ws.any fun q => Nat.beq q s.p) = true := List.any_eq_true.2 ⟨p, hp, hsp ▸ Nat.beq_refl _⟩
  simp only [hp', hsq, Nat.beq_refl, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true] at k
  obtain ⟨a, ha, ⟨i, hi, hia⟩, hf⟩ := k
  have hia := Nat.eq_of_beq_eq_true hia
  have hGf : Gf < N := by have := h.hN; rw [Nat.blt_eq] at this; exact this
  obtain ⟨et', ms, r⟩ := hsem a.1 Gf hGf ⟨(a.1, a.2.1), List.mem_map.2 ⟨a, ha, rfl⟩, rfl, hf⟩
  exact ⟨et', (matchg_iff_MS et' w).2 ms, a.1, hia ▸ hi, r⟩

end

end FourColor.Sym.Cover

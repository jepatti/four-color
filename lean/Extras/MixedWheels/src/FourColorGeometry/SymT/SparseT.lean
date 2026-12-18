import FourColorGeometry.Sym.Sparse

/-!
# Tagged certificate soundness (sparse checker with passive tags)

Same theorem as `Sym/Sparse.lean`, for automata whose letters are `(color, tag)` pairs. A tag is a passive mark on
a ring position (for wheels: is this ring vertex a hexagon's private vertex, or a corner). A Kempe change recolors
and never moves a tag, so the target trace has the same tag sequence as the source trace. The automaton `G` has one
relation per (color, tag); every bracket check pairs a `W` edge with the `G` relations of the same tag.

`cert_soundT`: if `CheckT` holds, then for every tagged word accepted by `W` and every chromogram `w` matching its
colors, some tagged word with the same tags is accepted by `G` and its colors match `w` too.
-/

namespace FourColor.SymT

open FourColor Color FourColor.Sym FourColor.Sym.Fast FourColor.Sym.Sparse
open FourColor.Sym.Cover (ceq)

/-- a tagged letter -/
abbrev TL := Color × Bool
abbrev TEdges := List (ℕ × TL × ℕ)

/-- `RunT E p ls q`: the tagged automaton `E` reads `ls` from `p` to `q` -/
def RunT (E : TEdges) : ℕ → List TL → ℕ → Prop
  | p, [], q => p = q
  | p, c :: ls, q => ∃ m, (p, c, m) ∈ E ∧ RunT E m ls q

theorem runT_append {E : TEdges} : ∀ (a b : List TL) (p r : ℕ),
    RunT E p (a ++ b) r ↔ ∃ q, RunT E p a q ∧ RunT E q b r
  | [], b, p, r => by simp [RunT]
  | c :: a, b, p, r => by
    simp only [List.cons_append, RunT, runT_append a b]
    constructor
    · rintro ⟨m, hm, q, h1, h2⟩; exact ⟨q, ⟨m, hm, h1⟩, h2⟩
    · rintro ⟨q, ⟨m, hm, h1⟩, h2⟩; exact ⟨m, hm, q, h1, h2⟩

theorem runT_single {E : TEdges} {p r : ℕ} {c : TL} : RunT E p [c] r ↔ (p, c, r) ∈ E := by
  simp [RunT]

/-- the target automaton: one sparse relation per color and tag -/
abbrev GT := Color → Bool → ST

/-- `G` reads the tagged word `ls` from `p` to `q` -/
def RunGT (G : GT) : ℕ → List TL → ℕ → Prop
  | p, [], q => p = q
  | p, c :: ls, q => ∃ m, Mem (G c.1 c.2).br p m ∧ RunGT G m ls q

theorem runGT_append {G : GT} : ∀ (a b : List TL) (p r : ℕ),
    RunGT G p (a ++ b) r ↔ ∃ q, RunGT G p a q ∧ RunGT G q b r
  | [], b, p, r => by simp [RunGT]
  | c :: a, b, p, r => by
    simp only [List.cons_append, RunGT, runGT_append a b]
    constructor
    · rintro ⟨m, hm, q, h1, h2⟩; exact ⟨q, ⟨m, hm, h1⟩, h2⟩
    · rintro ⟨q, ⟨m, hm, h1⟩, h2⟩; exact ⟨m, hm, q, h1, h2⟩

theorem runGT_single {G : GT} {p r : ℕ} {c : TL} : RunGT G p [c] r ↔ Mem (G c.1 c.2).br p r := by
  simp [RunGT]

/-- `G` realises `w` with tag sequence `tg` from `i` to `j` -/
def SemT (G : GT) (w : Chromogram) (tg : List Bool) (i j : ℕ) : Prop :=
  ∃ ls : List TL, MS (ls.map Prod.fst) w ∧ ls.map Prod.snd = tg ∧ RunGT G i ls j

theorem SemT.append {G : GT} {w1 w2 : Chromogram} {t1 t2 : List Bool} {i k j : ℕ} (h1 : SemT G w1 t1 i k)
    (h2 : SemT G w2 t2 k j) : SemT G (w1 ++ w2) (t1 ++ t2) i j := by
  obtain ⟨e1, m1, g1, r1⟩ := h1; obtain ⟨e2, m2, g2, r2⟩ := h2
  refine ⟨e1 ++ e2, ?_, ?_, (runGT_append _ _ _ _).2 ⟨k, r1, r2⟩⟩
  · simpa using m1.append m2
  · simp [g1, g2]

theorem semT_wrap {G : GT} {x y : Color} {tx ty : Bool} {t : GramSymbol} {w1 : Chromogram} {tg : List Bool}
    {i k l j : ℕ} (hx : Brk x) (hy : Brk y) (hp : PopOK t x y) (h1 : Mem (G x tx).br i k) (h2 : SemT G w1 tg k l)
    (h3 : Mem (G y ty).br l j) : SemT G (.push :: w1 ++ [t]) (tx :: tg ++ [ty]) i j := by
  obtain ⟨e1, ms, g1, r⟩ := h2
  refine ⟨(x, tx) :: e1 ++ [(y, ty)], ?_, ?_, ?_⟩
  · simpa using MS.pair MS.nil ms hx hy hp
  · simp [g1]
  · exact ⟨k, h1, (runGT_append _ _ _ _).2 ⟨l, r, runGT_single.2 h3⟩⟩

/-! ### Certificates -/

/-- tagged letter equality as a `Bool` -/
def teq (a b : TL) : Bool := ceq a.1 b.1 && (a.2 == b.2)

structure CItemT where
  p : ℕ
  q : ℕ
  rel : ST
  hc : List ℕ
  cv : List (List (List ℕ))
  hb : List (ℕ × TL × TL × ℕ × ℕ)

inductive CTT
  | leaf : CItemT → CTT
  | node : CTT → CTT → CTT

def CTT.toList : CTT → List CItemT
  | .leaf s => [s]
  | .node l r => l.toList ++ r.toList

def CTT.get : CTT → ℕ → CItemT
  | .leaf s, _ => s
  | .node l r, k => if k % 2 = 0 then l.get (k / 2) else r.get (k / 2)

def CTT.all (f : CItemT → Bool) : CTT → Bool
  | .leaf s => f s
  | .node l r => l.all f && r.all f

theorem CTT.get_mem : ∀ (t : CTT) (k : ℕ), t.get k ∈ t.toList
  | .leaf s, _ => by simp [CTT.get, CTT.toList]
  | .node l r, k => by
    unfold CTT.get CTT.toList
    split
    · exact List.mem_append.2 (Or.inl (CTT.get_mem l _))
    · exact List.mem_append.2 (Or.inr (CTT.get_mem r _))

theorem CTT.all_iff {f : CItemT → Bool} : ∀ {t : CTT}, t.all f = true ↔ ∀ s ∈ t.toList, f s = true
  | .leaf s => by simp [CTT.all, CTT.toList]
  | .node l r => by
    simp only [CTT.all, CTT.toList, Bool.and_eq_true, List.mem_append, CTT.all_iff (t := l), CTT.all_iff (t := r)]
    constructor
    · rintro ⟨h1, h2⟩ s (hs | hs)
      · exact h1 s hs
      · exact h2 s hs
    · intro h; exact ⟨fun s hs => h s (Or.inl hs), fun s hs => h s (Or.inr hs)⟩

theorem CTT.all_node {f : CItemT → Bool} {l r : CTT} (hl : l.all f = true) (hr : r.all f = true) :
    (CTT.node l r).all f = true := by simp [CTT.all, hl, hr]

def findHintT : List (ℕ × TL × TL × ℕ × ℕ) → ℕ → TL → TL → ℕ → ℕ
  | [], _, _, _, _ => 0
  | h :: hs, p0, x, y, p3 =>
    if (Nat.beq h.1 p0 && teq h.2.1 x && teq h.2.2.1 y && Nat.beq h.2.2.2.1 p3) = true then h.2.2.2.2
    else findHintT hs p0 x y p3

/-- bracket pair around `R`, row `i` (both letters keep their tags; the flipped pair too) -/
def brST (G : GT) (x y : TL) (R : ST) (i : ℕ) : ℕ :=
  comp3 (G x.1 x.2) R (G y.1 y.2) i ||| comp3 (G (oth x.1) x.2) R (G (oth y.1) y.2) i

def brET (G : GT) (x y : TL) (i : ℕ) : ℕ :=
  comp2 (G x.1 x.2) (G y.1 y.2) i ||| comp2 (G (oth x.1) x.2) (G (oth y.1) y.2) i

def ckAT (W : TEdges) (G : GT) (S : AStore) : Bool :=
  W.all fun e => !isC1 e.2.1.1 || domA S e.1 e.2.2 (G c1 e.2.1.2).look

def ckET (W : TEdges) (G : GT) (S : AStore) (e : ℕ × TL × ℕ) : Bool :=
  W.all fun f => !(Nat.beq e.2.2 f.1) || isC1 e.2.1.1 || isC1 f.2.1.1 || domA S e.1 f.2.2 (brET G e.2.1 f.2.1)

def ckBT (W : TEdges) (G : GT) (S : AStore) (s : CItemT) : Bool :=
  W.all fun e => !(Nat.beq e.2.2 s.p) || isC1 e.2.1.1 || W.all fun f => !(Nat.beq s.q f.1) || isC1 f.2.1.1 ||
    hintA S e.1 (findHintT s.hb e.1 e.2.1 f.2.1 f.2.2) f.2.2 (brST G e.2.1 f.2.1 s.rel)

def ckDT (T : CTT) (S : AStore) : Bool :=
  S.all fun g => g.2.all fun a =>
    Nat.beq (T.get a.h).p g.1 && (Nat.beq (T.get a.h).q a.r && sub (T.get a.h).rel a.rel)

def ckCT (T : CTT) (S : AStore) (s : CItemT) : Bool :=
  S.all fun g => !(Nat.beq g.1 s.q) ||
    allZip (fun a k c => Nat.beq (T.get k).p s.p && (Nat.beq (T.get k).q a.r &&
      covOK s.rel a.rel (T.get k).rel.rows c)) g.2 s.hc s.cv

def ckFT (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (s : CItemT) : Bool :=
  !(Ws.any fun p => Nat.beq p s.p) || !(Nat.beq s.q Wf) ||
    s.rel.rows.any fun a => (Gs.any fun i => Nat.beq i a.1) && (mk a.2).testBit Gf

def ckItemT (W : TEdges) (G : GT) (T : CTT) (S : AStore) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ)
    (s : CItemT) : Bool :=
  ckBT W G S s && ckCT T S s && ckFT Ws Wf Gs Gf s

structure CheckT (W : TEdges) (G : GT) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (T : CTT) (S : AStore) :
    Prop where
  h0 : (Ws.all fun p => !(Nat.beq p Wf)) = true
  h1 : ckAT W G S = true
  h2 : W.all (ckET W G S) = true
  h3 : T.all (ckItemT W G T S Ws Wf Gs Gf) = true
  h4 : ckDT T S = true

/-- the whole check as one `Bool` (for `decide`) -/
def checkTB (W : TEdges) (G : GT) (Ws : List ℕ) (Wf : ℕ) (Gs : List ℕ) (Gf : ℕ) (T : CTT) (S : AStore) : Bool :=
  (Ws.all fun p => !(Nat.beq p Wf)) && ckAT W G S && W.all (ckET W G S) && T.all (ckItemT W G T S Ws Wf Gs Gf) &&
    ckDT T S

theorem checkT_of {W : TEdges} {G : GT} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ} {T : CTT} {S : AStore}
    (h : checkTB W G Ws Wf Gs Gf T S = true) : CheckT W G Ws Wf Gs Gf T S := by
  simp only [checkTB, Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-! ### Soundness -/

def CGoodT (G : GT) (T : CTT) (p q : ℕ) (w : Chromogram) (tg : List Bool) : Prop :=
  ∃ s ∈ T.toList, s.p = p ∧ s.q = q ∧ ∀ i j, Mem s.rel.br i j → SemT G w tg i j

def AGoodT (G : GT) (S : AStore) (m q : ℕ) (w : Chromogram) (tg : List Bool) : Prop :=
  ∃ g ∈ S, g.1 = m ∧ ∃ a ∈ g.2, a.r = q ∧ ∀ i j, Mem a.rel.br i j → SemT G w tg i j

theorem agoodT_of_domA {G : GT} {S : AStore} {m q : ℕ} {f : ℕ → ℕ} {w : Chromogram} {tg : List Bool}
    (h : domA S m q f = true) (hf : ∀ i j, (f i).testBit j = true → SemT G w tg i j) : AGoodT G S m q w tg := by
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true] at h
  obtain ⟨g, hg, hk, hag⟩ := mem_grp ha
  exact ⟨g, hg, hk, a, hag, Nat.eq_of_beq_eq_true h.1, fun i j hm => hf i j (inside_sound h.2 hm)⟩

theorem agoodT_of_hintA {G : GT} {S : AStore} {m idx q : ℕ} {f : ℕ → ℕ} {w : Chromogram} {tg : List Bool}
    (h : hintA S m idx q f = true) (hf : ∀ i j, (f i).testBit j = true → SemT G w tg i j) :
    AGoodT G S m q w tg := by
  unfold hintA at h
  split at h
  · rename_i a hn
    simp only [Bool.and_eq_true] at h
    obtain ⟨g, hg, hk, hag⟩ := mem_grp (mem_of_nth hn)
    exact ⟨g, hg, hk, a, hag, Nat.eq_of_beq_eq_true h.1, fun i j hm => hf i j (inside_sound h.2 hm)⟩
  · exact absurd h (by decide)

section
variable {W : TEdges} {G : GT} {Ws : List ℕ} {Wf : ℕ} {Gs : List ℕ} {Gf : ℕ} {T : CTT} {S : AStore}

theorem semT_brS {x y : TL} {t : GramSymbol} {w1 : Chromogram} {tg : List Bool} (hx : Brk x.1) (hy : Brk y.1)
    (hp : PopOK t x.1 y.1) {R : ST} (hR : ∀ i j, Mem R.br i j → SemT G w1 tg i j)
    {i j : ℕ} (hij : (brST G x y R i).testBit j = true) : SemT G (.push :: w1 ++ [t]) (x.2 :: tg ++ [y.2]) i j := by
  unfold brST at hij
  rw [Nat.testBit_or, Bool.or_eq_true] at hij
  rcases hij with h | h
  · obtain ⟨k, l, h1, h2, h3⟩ := mem_comp3 h
    exact semT_wrap hx hy hp h1 (hR _ _ h2) h3
  · obtain ⟨k, l, h1, h2, h3⟩ := mem_comp3 h
    exact semT_wrap (brk_oth hx) (brk_oth hy) (popOK_oth hx hy hp) h1 (hR _ _ h2) h3

theorem semT_brE {x y : TL} {t : GramSymbol} (hx : Brk x.1) (hy : Brk y.1) (hp : PopOK t x.1 y.1)
    {i j : ℕ} (hij : (brET G x y i).testBit j = true) :
    SemT G (.push :: ([] : Chromogram) ++ [t]) (x.2 :: ([] : List Bool) ++ [y.2]) i j := by
  unfold brET at hij
  rw [Nat.testBit_or, Bool.or_eq_true] at hij
  have s0 : ∀ a, SemT G [] [] a a := fun a => ⟨[], MS.nil, rfl, rfl⟩
  rcases hij with h | h
  · obtain ⟨k, h1, h3⟩ := mem_comp2 h
    exact semT_wrap hx hy hp h1 (s0 k) h3
  · obtain ⟨k, h1, h3⟩ := mem_comp2 h
    exact semT_wrap (brk_oth hx) (brk_oth hy) (popOK_oth hx hy hp) h1 (s0 k) h3

theorem itemT_of_mem (h : CheckT W G Ws Wf Gs Gf T S) {s : CItemT} (hs : s ∈ T.toList) :
    ckBT W G S s = true ∧ ckCT T S s = true ∧ ckFT Ws Wf Gs Gf s = true := by
  have k := CTT.all_iff.1 h.h3 s hs
  unfold ckItemT at k
  simp only [Bool.and_eq_true] at k
  exact ⟨k.1.1, k.1.2, k.2⟩

theorem good_stepT (h : CheckT W G Ws Wf Gs Gf T S) {p m q : ℕ} {w wa : Chromogram} {t1 t2 : List Bool}
    (h1 : (p = m ∧ w = [] ∧ t1 = []) ∨ CGoodT G T p m w t1) (h2 : AGoodT G S m q wa t2) :
    CGoodT G T p q (w ++ wa) (t1 ++ t2) := by
  obtain ⟨g, hg, hgm, a, ha, haq, has⟩ := h2
  subst hgm; subst haq
  rcases h1 with ⟨hpm, hw, ht⟩ | ⟨s, hs, hsp, hsq, hRs⟩
  · subst hpm; subst hw; subst ht
    have k := List.all_eq_true.1 (List.all_eq_true.1 h.h4 g hg) a ha
    simp only [Bool.and_eq_true] at k
    obtain ⟨k1, k2, k3⟩ := k
    refine ⟨_, CTT.get_mem T a.h, Nat.eq_of_beq_eq_true k1, Nat.eq_of_beq_eq_true k2, ?_⟩
    intro i j hm
    simpa using has i j (sub_sound k3 hm)
  · subst hsp
    have k := List.all_eq_true.1 (itemT_of_mem h hs).2.1 g hg
    rw [← hsq] at k
    simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at k
    obtain ⟨kk, c, hk⟩ := allZip_sound k a ha
    simp only [Bool.and_eq_true] at hk
    obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨_, CTT.get_mem T kk, Nat.eq_of_beq_eq_true k1, Nat.eq_of_beq_eq_true k2, ?_⟩
    intro i j hij
    obtain ⟨cs, hr, hj⟩ := ST.mem_rows_of_mem hij
    obtain ⟨l, m1, m2⟩ := covOK_sound k3 i cs j hr hj
    exact (hRs _ _ m1).append (has _ _ m2)

theorem soundT (h : CheckT W G Ws Wf Gs Gf T S) {et : List Color} {w : Chromogram} (hm : MS et w) :
    ∀ ls : List TL, ls.map Prod.fst = et → ∀ p q, ls ≠ [] → RunT W p ls q →
      CGoodT G T p q w (ls.map Prod.snd) := by
  induction hm with
  | nil => intro ls hls p q hne; exact absurd (List.map_eq_nil_iff.1 hls) hne
  | @skip et w hm ih =>
    intro ls hls p q _ hr
    obtain ⟨l1, l2, rfl, h1, h2⟩ := List.map_eq_append_iff.1 hls
    obtain ⟨c, rfl, hc⟩ := List.map_eq_singleton_iff.1 h2
    obtain ⟨m, hr1, hr2⟩ := (runT_append _ _ _ _).1 hr
    have hr2 := runT_single.1 hr2
    have hat : AGoodT G S m q [.skip] [c.2] := by
      have k := List.all_eq_true.1 h.h1 _ hr2
      have k : domA S m q (G c1 c.2).look = true := by simpa [isC1, hc] using k
      refine agoodT_of_domA k ?_
      intro i j hij
      refine ⟨[(c1, c.2)], by simpa using MS.skip MS.nil, rfl, runGT_single.2 (ST.mem_of_look hij)⟩
    have key : CGoodT G T p q (w ++ [.skip]) (l1.map Prod.snd ++ [c.2]) := by
      refine good_stepT h ?_ hat
      by_cases he : l1 = []
      · subst he; exact Or.inl ⟨hr1, hm.nil_of_nil h1.symm, rfl⟩
      · exact Or.inr (ih l1 h1 p m he hr1)
    simpa using key
  | @pair et w et1 w1 x y t hm hm1 hx hy hp ih ih1 =>
    intro ls hls p q _ hr
    have hls : ls.map Prod.fst = et ++ (x :: (et1 ++ [y])) := by simpa using hls
    obtain ⟨l0, lr, rfl, h0, hr0⟩ := List.map_eq_append_iff.1 hls
    obtain ⟨cx, lr', rfl, hcx, hr0'⟩ := List.map_eq_cons_iff.1 hr0
    obtain ⟨l1, ly, rfl, h1, hy'⟩ := List.map_eq_append_iff.1 hr0'
    obtain ⟨cy, rfl, hcy⟩ := List.map_eq_singleton_iff.1 hy'
    have hr : RunT W p (l0 ++ ([cx] ++ (l1 ++ [cy]))) q := by simpa using hr
    obtain ⟨m, hrA, hr⟩ := (runT_append _ _ _ _).1 hr
    obtain ⟨m1, hrx, hr⟩ := (runT_append _ _ _ _).1 hr
    obtain ⟨m2, hr2, hry⟩ := (runT_append _ _ _ _).1 hr
    have hrx := runT_single.1 hrx
    have hry := runT_single.1 hry
    have hx' : Brk cx.1 := hcx ▸ hx
    have hy'' : Brk cy.1 := hcy ▸ hy
    have hp' : PopOK t cx.1 cy.1 := hcx ▸ hcy ▸ hp
    have hx1 : isC1 cx.1 = false := by rcases hx' with h | h <;> rw [h] <;> rfl
    have hy1 : isC1 cy.1 = false := by rcases hy'' with h | h <;> rw [h] <;> rfl
    have hat : AGoodT G S m q (.push :: w1 ++ [t]) (cx.2 :: l1.map Prod.snd ++ [cy.2]) := by
      by_cases he : l1 = []
      · subst he
        have hw1 := hm1.nil_of_nil h1.symm
        have hmm : m1 = m2 := hr2
        subst hmm; subst hw1
        have k := List.all_eq_true.1 (List.all_eq_true.1 h.h2 _ hrx) _ hry
        have k : domA S m q (brET G cx cy) = true := by simpa [Nat.beq_refl, hx1, hy1] using k
        exact agoodT_of_domA k (fun i j hij => by simpa using semT_brE hx' hy'' hp' hij)
      · obtain ⟨s, hs, rfl, rfl, hRs⟩ := ih1 l1 h1 m1 m2 he hr2
        have k := List.all_eq_true.1 (itemT_of_mem h hs).1 _ hrx
        dsimp only at k
        simp only [Nat.beq_refl, hx1, Bool.not_true, Bool.false_or, Bool.or_false] at k
        have k := List.all_eq_true.1 k _ hry
        dsimp only at k
        simp only [Nat.beq_refl, hy1, Bool.not_true, Bool.false_or, Bool.or_false] at k
        exact agoodT_of_hintA k (fun i j hij => semT_brS hx' hy'' hp' hRs hij)
    have key : CGoodT G T p q (w ++ (.push :: w1 ++ [t])) (l0.map Prod.snd ++ (cx.2 :: l1.map Prod.snd ++ [cy.2])) := by
      refine good_stepT h ?_ hat
      by_cases he : l0 = []
      · subst he; exact Or.inl ⟨hrA, hm.nil_of_nil h0.symm, rfl⟩
      · exact Or.inr (ih l0 h0 p m he hrA)
    simpa using key

/-- **Tagged certificate soundness.** -/
theorem cert_soundT (h : CheckT W G Ws Wf Gs Gf T S) {ls : List TL} {p : ℕ} (hp : p ∈ Ws)
    (hr : RunT W p ls Wf) {w : Chromogram} (hm : matchg [] (ls.map Prod.fst) w) :
    ∃ ls' : List TL, matchg [] (ls'.map Prod.fst) w ∧ ls'.map Prod.snd = ls.map Prod.snd ∧
      ∃ i ∈ Gs, RunGT G i ls' Gf := by
  have hne : ls ≠ [] := by
    rintro rfl
    have e : p = Wf := hr
    have k := List.all_eq_true.1 h.h0 p hp
    rw [e, Nat.beq_refl] at k; exact absurd k (by decide)
  obtain ⟨s, hs, hsp, hsq, hsem⟩ := soundT h ((matchg_iff_MS _ w).1 hm) ls rfl _ _ hne hr
  have k := (itemT_of_mem h hs).2.2
  unfold ckFT at k
  have hp' : (Ws.any fun q => Nat.beq q s.p) = true := List.any_eq_true.2 ⟨p, hp, hsp ▸ Nat.beq_refl _⟩
  simp only [hp', hsq, Nat.beq_refl, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true] at k
  obtain ⟨a, ha, ⟨i, hi, hia⟩, hf⟩ := k
  have hia := Nat.eq_of_beq_eq_true hia
  obtain ⟨ls', ms, hg, r⟩ := hsem a.1 Gf (ST.mem_of_mem_rows ha (testBit_mk.1 hf))
  exact ⟨ls', (matchg_iff_MS _ w).2 ms, hg, a.1, hia ▸ hi, r⟩

end

end FourColor.SymT

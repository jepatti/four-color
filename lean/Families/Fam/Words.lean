module

public import Fam.Ext

@[expose] public section

/-!
# Ring words of the contracted member, for every length of the run

A coloring of the contracted member gives the color of the hub to every second ring face along the run. After a renaming its ring
word therefore reads: a short prefix that ends in the hub color, then `y, hub` again and again, then the end piece. `WordOK` checks once
that an automaton `V` accepts all of these: the prefixes one by one, the loop as one step, and the end piece layer by layer, where a layer
lists the colorings of the faces that still matter together with the state reached.
-/

namespace Fam

open _root_.List Color Fam.Sym
open FCT.Dred (Conf)

/-! ### Transition tables -/

/-- row `q` lists the targets of the letters 0, 1, 2, 3, with 0 for none -/
abbrev Tab := List (ℕ × ℕ × ℕ × ℕ)

def Tab.st (t : Tab) (q : ℕ) (c : Color) : ℕ :=
  let r := t.getD q (0, 0, 0, 0)
  match c with
  | c0 => r.1
  | c1 => r.2.1
  | c2 => r.2.2.1
  | c3 => r.2.2.2

/-- the state after a word -/
def Tab.go (t : Tab) : ℕ → List Color → ℕ
  | q, [] => q
  | q, c :: w => go t (t.st q c) w

def Tab.ok (t : Tab) (E : Edges) : Bool := (range t.length).all fun i => [c0, c1, c2, c3].all fun c =>
  let j := t.st i c
  Nat.beq j 0 || (E.contains (i, c, j) && !Nat.beq i 0)

theorem mem_col (c : Color) : c ∈ [c0, c1, c2, c3] := by cases c <;> simp

theorem Tab.mem {t : Tab} {E : Edges} (h : t.ok E = true) {q : ℕ} {c : Color} (hj : t.st q c ≠ 0) :
    (q, c, t.st q c) ∈ E ∧ q ≠ 0 := by
  by_cases hq : q < t.length
  · have := all_eq_true.mp (all_eq_true.mp h q (mem_range.mpr hq)) c (mem_col c)
    simp only [Bool.or_eq_true, Bool.and_eq_true, contains_iff_mem, Bool.not_eq_true'] at this
    obtain ⟨h1, h2⟩ := this.resolve_left (fun h => hj (Nat.eq_of_beq_eq_true h))
    exact ⟨h1, fun h0 => by rw [h0] at h2; exact absurd h2 (by decide)⟩
  · exfalso; apply hj
    unfold Tab.st
    rw [getD_eq_getElem?_getD, getElem?_eq_none (by omega)]
    cases c <;> rfl

theorem Tab.go_append (t : Tab) : ∀ (u v : List Color) (q : ℕ), t.go q (u ++ v) = t.go (t.go q u) v
  | [], _, _ => rfl
  | c :: u, v, q => go_append t u v (t.st q c)

theorem Tab.run {t : Tab} {E : Edges} (h : t.ok E = true) : ∀ (w : List Color) (q : ℕ), t.go q w ≠ 0 → Run E q w (t.go q w)
  | [], _, _ => rfl
  | c :: w, q, hw => by
    have hz : ∀ w : List Color, t.go 0 w = 0 := by
      intro w
      induction w with
      | nil => rfl
      | cons c w ih =>
        have : t.st 0 c = 0 := by by_contra h'; exact (Tab.mem h h').2 rfl
        rw [Tab.go, this, ih]
    have : t.st q c ≠ 0 := fun h' => hw (by rw [Tab.go, h', hz])
    exact ⟨_, (Tab.mem h this).1, Tab.run h w _ hw⟩

/-- the states a word can reach -/
def runR (E : Edges) : List ℕ → List Color → List ℕ
  | S, [] => S
  | S, c :: w => runR E (E.filterMap fun e => if S.contains e.1 && decide (e.2.1 = c) then some e.2.2 else none) w

theorem run_of_mem {E : Edges} : ∀ {w : List Color} {S : List ℕ} {x : ℕ}, x ∈ runR E S w → ∃ s ∈ S, Run E s w x
  | [], S, x, h => ⟨x, h, rfl⟩
  | c :: w, S, x, h => by
    obtain ⟨m, hm, hr⟩ := run_of_mem (w := w) h
    obtain ⟨⟨a, d, b⟩, he, h1⟩ := mem_filterMap.1 hm
    simp only [contains_eq_mem, Bool.and_eq_true, decide_eq_true_eq, Option.ite_none_right_eq_some, Option.some.injEq] at h1
    obtain ⟨⟨h1, rfl⟩, rfl⟩ := h1
    exact ⟨a, h1, _, he, hr⟩

/-! ### The end piece, layer by layer -/

/-- how a color relates to earlier ones: 2 equal, 1 different, 0 free -/
def okC : List ℕ → List Color → Color → Bool
  | k :: ks, v :: vs, c => (if k = 2 then decide (c = v) else if k = 1 then decide (c ≠ v) else true) && okC ks vs c
  | _, _, _ => true

/-- keep the marked entries -/
def pick {α : Type*} : List Bool → List α → List α
  | true :: ks, x :: xs => x :: pick ks xs
  | false :: ks, _ :: xs => pick ks xs
  | _, _ => []

theorem pick_map {α β : Type*} (f : α → β) : ∀ (ks : List Bool) (xs : List α), pick ks (xs.map f) = (pick ks xs).map f
  | [], xs => by cases xs <;> rfl
  | true :: ks, [] => rfl
  | false :: ks, [] => rfl
  | true :: ks, x :: xs => by simp [pick, pick_map f ks xs]
  | false :: ks, x :: xs => by simp [pick, pick_map f ks xs]

/-- one face of the piece: is it a letter, how it relates to the faces that still matter, and which of them matter afterwards -/
abbrev FStep := Bool × List ℕ × List Bool

/-- a layer: for each state, the colorings (of the faces that still matter) that reach it; a search tree on the state -/
inductive Layer
  | nil
  | leaf (q : ℕ) (cs : List (List Color))
  | node (m : ℕ) (a b : Layer)

def Layer.get : Layer → ℕ → List (List Color)
  | .nil, _ => []
  | .leaf q cs, x => bif Nat.beq q x then cs else []
  | .node m a b, x => bif Nat.blt x m then a.get x else b.get x

def Layer.all (f : ℕ → List (List Color) → Bool) : Layer → Bool
  | .nil => true
  | .leaf q cs => f q cs
  | .node _ a b => a.all f && b.all f

theorem Layer.all_get {f : ℕ → List (List Color) → Bool} {x : ℕ} {v : List Color} : ∀ {L : Layer}, L.all f = true → v ∈ L.get x →
    ∃ cs, f x cs = true ∧ v ∈ cs
  | .nil, _, h => by simp [Layer.get] at h
  | .leaf q cs, h1, h => by
    simp only [Layer.get] at h
    cases hq : Nat.beq q x
    · rw [hq] at h; simp at h
    · rw [hq] at h
      obtain rfl := Nat.eq_of_beq_eq_true hq
      exact ⟨cs, h1, h⟩
  | .node m a b, h1, h => by
    simp only [Layer.all, Bool.and_eq_true] at h1
    simp only [Layer.get] at h
    cases hq : Nat.blt x m
    · rw [hq] at h; exact all_get h1.2 h
    · rw [hq] at h; exact all_get h1.1 h

/-- one step: every way to go on from the layer `L` is in the layer `M` -/
def stepF (t : Tab) (s : FStep) (L M : Layer) : Bool :=
  L.all fun q cs => [c0, c1, c2, c3].all fun c =>
    let D := M.get (if s.1 then t.st q c else q)
    cs.all fun v => !okC s.2.1 v c || D.contains (pick s.2.2 (c :: v))

/-- the listed layers are closed under the steps, and the last one has only the accepting state -/
def chkF (t : Tab) (fin : ℕ) : List FStep → Layer → List Layer → Bool
  | [], L, _ => L.all fun q _ => Nat.beq q fin
  | s :: r, L, M :: Ms => stepF t s L M && chkF t fin r M Ms
  | _ :: _, _, [] => false

/-- the steps for the faces in the given order -/
def mkF (rel : ℕ → ℕ → ℕ) (isL : ℕ → Bool) : List ℕ → List ℕ → List (List Bool) → List FStep
  | _, [], _ => []
  | seen, x :: r, ks => (isL x, seen.map (rel x), ks.headD []) :: mkF rel isL (pick (ks.headD []) (x :: seen)) r ks.tail

theorem okC_of {rel : ℕ → ℕ → ℕ} {ψ : ℕ → Color} (h : ∀ x y, (rel x y = 2 → ψ x = ψ y) ∧ (rel x y = 1 → ψ x ≠ ψ y)) (x : ℕ) :
    ∀ seen : List ℕ, okC (seen.map (rel x)) (seen.map ψ) (ψ x) = true
  | [] => rfl
  | y :: ys => by
    simp only [map_cons, okC, Bool.and_eq_true]
    refine ⟨?_, okC_of h x ys⟩
    split_ifs with h1 h2
    · exact decide_eq_true ((h x y).1 h1)
    · exact decide_eq_true ((h x y).2 h2)
    · rfl

theorem chkF_sound {rel : ℕ → ℕ → ℕ} {isL : ℕ → Bool} {t : Tab} {fin : ℕ} {ψ : ℕ → Color}
    (hR : ∀ x y, (rel x y = 2 → ψ x = ψ y) ∧ (rel x y = 1 → ψ x ≠ ψ y)) :
    ∀ (ord seen : List ℕ) (ks : List (List Bool)) (L : Layer) (Ms : List Layer) (q : ℕ),
    chkF t fin (mkF rel isL seen ord ks) L Ms = true → seen.map ψ ∈ L.get q → t.go q ((ord.filter isL).map ψ) = fin
  | [], seen, ks, L, Ms, q, h, hL => by
    simp only [mkF, chkF] at h
    obtain ⟨_, this, -⟩ := Layer.all_get h hL
    exact Nat.eq_of_beq_eq_true this
  | _ :: _, _, _, _, [], _, h, _ => by simp [mkF, chkF] at h
  | x :: ord, seen, ks, L, M :: Ms, q, h, hL => by
    simp only [mkF, chkF, Bool.and_eq_true] at h
    obtain ⟨h1, h⟩ := h
    have hm : (pick (ks.headD []) (x :: seen)).map ψ ∈ M.get (if isL x then t.st q (ψ x) else q) := by
      obtain ⟨cs, h2, hv⟩ := Layer.all_get h1 hL
      have h3 := all_eq_true.mp (all_eq_true.mp h2 _ (mem_col (ψ x))) _ hv
      simp only [okC_of hR x seen, Bool.not_true, Bool.false_or, contains_iff_mem] at h3
      rw [← pick_map, map_cons]; exact h3
    have ih := chkF_sound hR ord _ ks.tail _ Ms _ h hm
    rw [filter_cons]
    cases hl : isL x
    · simpa [hl] using ih
    · simpa [hl, Tab.go] using ih

/-! ### All words of a contracted member -/

namespace Piece

variable (P : Piece) (X : Cut)

/-- the code of the first ring face -/
def fst : ℕ := if P.a = 1 then P.l + 4 else P.l + 5

/-- two faces of the piece get the same color (2), or different ones (1) -/
def rel (x y : ℕ) : ℕ :=
  if X.xs.any fun d => decide (P.f0 d.1 = x ∧ P.o0 d.1 = y) then 2
  else if ((range P.B).any fun d => decide (P.f0 d = x ∧ P.o0 d = y ∧ P.e0 d ≠ d) && !(P.xL X).any fun q => Nat.beq q.1 d) ||
    decide ((x + 1 = y ∧ 2 ≤ x ∧ x + P.a ≤ P.l + 4) ∨ (y + 1 = x ∧ 2 ≤ y ∧ y + P.a ≤ P.l + 4) ∨ (x = 2 ∧ y = P.l + 9) ∨ (x = P.l + 9 ∧ y = 2)) then 1
  else 0

/-- the first ring face is joined to the hub, directly or through one inner face -/
def joined : Bool := X.xs.any fun d => decide (P.f0 d.1 = P.l + 4) &&
  (decide (P.o0 d.1 = P.l + 9) || X.xs.any fun d' => decide (P.f0 d'.1 = P.o0 d.1 ∧ P.o0 d'.1 = P.l + 9))

/-- the place of the first ring face of the hub's color, apart from the first letter -/
def J : ℕ := if P.a + X.s = 0 then 2 else P.a + X.s

/-- the prefixes that can occur, up to renaming -/
def pres : List (List Color) := (vecs (P.J X + 1)).filter fun v =>
  let c := fun i => v.getD i c0
  decide (c 0 = c0 ∧ c 1 = c1) && (decide (P.J X < 2) || decide (c 2 ≠ c3)) && ((range (P.J X)).all fun i => decide (c i ≠ c (i + 1))) &&
    (!decide (P.a + X.s = 0) || decide (c 2 = c 0)) && (!(decide (P.a = 1) && P.joined X) || decide (c (P.J X) = c 0))

/-- everything checked about the automaton `V` -/
structure WordOK (V : VA) (t : Tab) (f : ℕ) (ord : List ℕ) (ks : List (List Bool)) (C : List FStep) (L : Layer) (Ms : List Layer) : Prop where
  tab : t.ok V.E = true
  fin : V.acc.contains f = true ∧ f ≠ 0
  letters : ord.filter (fun x => decide (x ≤ P.l + 4)) = P.tailRing
  steps : mkF (P.rel X) (fun x => decide (x ≤ P.l + 4)) [P.l + 9, P.fst] ord ks = C
  tail : chkF t f C L Ms = true
  pre : (P.pres X).all (fun v =>
    let h := v.getD (P.J X) c0
    let b1 := (runR V.E V.st v).headD 0
    let b := t.st (t.st b1 (if h = c0 then c1 else c0)) h
    (runR V.E V.st v).contains b1 && (L.get b).contains [h, c0] &&
      [c0, c1, c2, c3].all fun y => decide (y = h) || (Nat.beq (t.st (t.st b1 y) h) b && Nat.beq (t.st (t.st b y) h) b)) = true

variable {P X}

/-- a normalised coloring of the member of length `n` with the contracted edges removed -/
structure Contracted (P : Piece) (X : Cut) (n : ℕ) (χ : ℕ → Color) : Prop where
  eq : ∀ y, P.In X n y → χ (P.fS n (P.eS n y)) = χ (P.fS n y)
  ne : ∀ y < P.B + 9 * n, P.eS n y ≠ y → ¬ P.In X n y → χ (P.fS n (P.eS n y)) ≠ χ (P.fS n y)
  adj : ∀ i < P.k n, χ i ≠ χ ((i + 1) % P.k n)
  c0 : χ 0 = Color.c0
  c1 : χ 1 = Color.c1
  c2 : χ 2 ≠ Color.c3

section
variable (hP : P.Ok) (hX : OkX P X) {n : ℕ} (hn : 1 ≤ n) {χ : ℕ → Color} (hχ : P.Contracted X n χ)
include hP hX hn hχ

theorem leg_color {s : ℕ} (hs : Leg X n s) : χ (P.a + s) = χ (P.k n) := by
  obtain ⟨-, f0, e0, -⟩ := leg_facts hP hn hs.2.1 (show 0 < 4 by decide)
  obtain ⟨-, f1, e1, -⟩ := leg_facts hP hn hs.2.1 (show 1 < 4 by decide)
  obtain ⟨-, f2, -⟩ := leg_facts hP hn hs.2.1 (show 2 < 4 by decide)
  obtain ⟨-, f3, -⟩ := leg_facts hP hn hs.2.1 (show 3 < 4 by decide)
  have h0 := hχ.eq _ (.inl ⟨s, 0, hs, by decide, rfl⟩)
  have h1 := hχ.eq _ (.inl ⟨s, 1, hs, by decide, rfl⟩)
  rw [e0, f3, f0] at h0
  rw [e1, f2, f1] at h1
  exact h0.symm.trans h1.symm

theorem xs_eq {d r : ℕ} (h : (d, r) ∈ X.xs) : χ (P.lab n (P.f0 d)) = χ (P.lab n (P.o0 d)) := by
  have hb := (xs_facts hP hn hX h).1
  have := hχ.eq d (.inr ⟨r, h⟩)
  rw [(other hP hn hb).1, fS_b n hb] at this
  exact this.symm

theorem rel_sound (hpar : n % 2 = X.s % 2) (hsn : X.s ≤ n) (x y : ℕ) :
    (P.rel X x y = 2 → χ (P.lab n x) = χ (P.lab n y)) ∧ (P.rel X x y = 1 → χ (P.lab n x) ≠ χ (P.lab n y)) := by
  have ha := hP.a_le
  unfold rel
  split_ifs with h1 h2
  · refine ⟨fun _ => ?_, fun h => by omega⟩
    simp only [any_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨d, r⟩, hd, rfl, rfl⟩ := h1
    exact xs_eq hP hX hn hχ hd
  · refine ⟨fun h => by omega, fun _ => ?_⟩
    simp only [Bool.or_eq_true, any_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_range, Bool.not_eq_true'] at h2
    rcases h2 with ⟨d, hd, ⟨rfl, rfl, h0⟩, h3⟩ | h2
    · have e : P.eS n d ≠ d := fun e => h0 (by rw [e_in hd (by
        rcases base_cases hP hn hd with ⟨h, -⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩ | ⟨-, -, e'⟩
        · exact h
        all_goals rw [e'] at e; unfold Piece.u at e; omega)] at e; exact e)
      have := hχ.ne d (by omega) e fun h => by
        obtain ⟨r, h⟩ := in_xL hP hn hX h hd
        rw [any_eq_false] at h3
        exact h3 _ h (Nat.beq_refl _)
      rw [(other hP hn hd).1, fS_b n hd] at this
      exact this.symm
    · have R : ∀ i, 2 ≤ i → i + P.a ≤ P.l + 4 → χ (P.lab n i) ≠ χ (P.lab n (i + 1)) := by
        intro i h1 h2
        have e1 : P.lab n i = P.a + n + i - 1 := by unfold lab; split_ifs <;> omega
        have e2 : P.lab n (i + 1) = (P.a + n + i - 1 + 1) % P.k n := by
          by_cases h : i + P.a = P.l + 4
          · rw [show P.a + n + i - 1 + 1 = P.k n by unfold k; omega, Nat.mod_self]; unfold lab; split_ifs <;> omega
          · rw [Nat.mod_eq_of_lt (by unfold k; omega)]; unfold lab; split_ifs <;> omega
        rw [e1, e2]; exact hχ.adj _ (by unfold k; omega)
      have R2 : χ (P.lab n 2) ≠ χ (P.lab n (P.l + 9)) := by
        rw [lab_hub, ← leg_color hP hX hn hχ ⟨hsn, le_rfl, hpar⟩, show P.lab n 2 = (P.a + n + 1) % P.k n by
          rw [Nat.mod_eq_of_lt (by unfold k; omega)]; unfold lab; split_ifs <;> omega]
        exact (hχ.adj _ (by unfold k; omega)).symm
      rcases h2 with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact R _ h1 h2
      · exact (R _ h1 h2).symm
      · exact R2
      · exact R2.symm
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩

omit hP hX hn hχ in
theorem mem_vecs : ∀ v : List Color, v ∈ vecs v.length
  | [] => by simp [vecs]
  | c :: v => mem_flatMap.2 ⟨c, mem_col c, mem_map.2 ⟨v, mem_vecs v, rfl⟩⟩

theorem mem_pres (hpar : n % 2 = X.s % 2) (hJ : P.J X + 2 ≤ P.a + n) : (range (P.J X + 1)).map χ ∈ P.pres X := by
  have ha := hP.a_le
  have hj : 1 ≤ P.J X := by unfold J; split_ifs <;> omega
  have hd : ∀ i ≤ P.J X, ((range (P.J X + 1)).map χ).getD i c0 = χ i := by
    intro i hi
    rw [getD_eq_getElem _ _ (by simp; omega)]; simp
  have hk : P.J X + 1 < P.k n := by unfold k; omega
  refine mem_filter.2 ⟨by simpa using mem_vecs ((range (P.J X + 1)).map χ), ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, all_eq_true, mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [hd 0 (by omega)]; exact hχ.c0
  · rw [hd 1 hj]; exact hχ.c1
  · rcases Nat.lt_or_ge (P.J X) 2 with h | h
    · exact .inl h
    · right; rw [hd 2 h]; exact hχ.c2
  · intro i hi
    rw [hd i hi.le, hd (i + 1) hi]
    have := hχ.adj i (by omega)
    rwa [Nat.mod_eq_of_lt (by omega)] at this
  · by_cases h : P.a + X.s = 0
    · right
      have hJ2 : P.J X = 2 := ite_eq_left h
      rw [hd 0 (by omega), hd 2 (by omega)]
      have e0 := leg_color hP hX hn hχ (s := 0) ⟨by omega, by omega, by omega⟩
      have e2 := leg_color hP hX hn hχ (s := 2) ⟨by omega, by omega, by omega⟩
      rw [show P.a + 0 = 0 by omega] at e0; rw [show P.a + 2 = 2 by omega] at e2
      rw [e0, e2]
    · exact .inl h
  · by_cases h : P.a = 1 ∧ P.joined X = true
    · right
      have hJ2 : P.J X = P.a + X.s := ite_eq_right (by omega)
      rw [hd 0 (by omega), hd _ le_rfl, hJ2, leg_color hP hX hn hχ ⟨le_rfl, by omega, rfl⟩]
      obtain ⟨h1, h2⟩ := h
      simp only [joined, any_eq_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2
      obtain ⟨⟨d, r⟩, hd, e1, h2⟩ := h2
      have e3 := xs_eq hP hX hn hχ hd
      have l4 : P.lab n (P.l + 4) = 0 := by unfold lab; split_ifs <;> omega
      dsimp only at e1 h2
      rw [e1, l4] at e3
      rw [e3, ← lab_hub]
      rcases h2 with h2 | ⟨⟨d', r'⟩, hd', e4, e5⟩
      · rw [h2]
      · dsimp only at e4 e5
        have := xs_eq hP hX hn hχ hd'
        rw [e4, e5] at this; exact this.symm
    · left
      cases h1 : P.joined X
      · simp
      · simp only [Bool.and_true, decide_eq_false_iff_not]; exact fun h2 => h ⟨h2, h1⟩

/-- **The ring word of a contracted member is accepted.** -/
theorem word_acc {V : VA} {t : Tab} {f : ℕ} {ord : List ℕ} {ks : List (List Bool)} {C : List FStep} {L : Layer} {Ms : List Layer}
    (hV : P.WordOK X V t f ord ks C L Ms) (hpar : n % 2 = X.s % 2) (hJ : P.J X + 2 ≤ P.a + n) : V.Acc ((range (P.k n)).map χ) := by
  have ha := hP.a_le
  have hJ1 : X.s ≤ P.J X ∧ P.J X % 2 = (P.a + X.s) % 2 ∧ P.a + X.s ≤ P.J X := by unfold J; split_ifs <;> omega
  have hpre := all_eq_true.1 hV.pre _ (mem_pres hP hX hn hχ hpar hJ)
  set H := χ (P.k n) with hH
  have hleg : ∀ i, P.J X ≤ i → i ≤ P.a + n → i % 2 = P.J X % 2 → χ i = H := by
    intro i h1 h2 h3
    have := leg_color hP hX hn hχ (s := i - P.a) ⟨by omega, by omega, by omega⟩
    rwa [show P.a + (i - P.a) = i by omega] at this
  have hy : ∀ i, P.J X ≤ i → i < P.a + n → i % 2 = P.J X % 2 → χ (i + 1) ≠ H := by
    intro i h1 h2 h3
    rw [← hleg i h1 h2.le h3]
    have := hχ.adj i (by unfold k; omega)
    rw [Nat.mod_eq_of_lt (by unfold k; omega)] at this
    exact this.symm
  have hd : ((range (P.J X + 1)).map χ).getD (P.J X) c0 = H := by
    rw [getD_eq_getElem _ _ (by simp)]; simpa using hleg _ le_rfl (by omega) rfl
  dsimp only at hpre
  rw [hd] at hpre
  set b1 := (runR V.E V.st ((range (P.J X + 1)).map χ)).headD 0
  set b := t.st (t.st b1 (if H = c0 then c1 else c0)) H
  simp only [Bool.and_eq_true, Bool.or_eq_true, contains_iff_mem, all_eq_true, decide_eq_true_eq, Nat.beq_eq] at hpre
  obtain ⟨⟨p1, p2⟩, p3⟩ := hpre
  obtain ⟨m, hm⟩ : ∃ m, P.a + n = P.J X + 2 * (m + 1) := ⟨(P.a + n - P.J X) / 2 - 1, by omega⟩
  have loop : ∀ j ≤ m, t.go b1 ((range' (P.J X + 1) (2 * (j + 1))).map χ) = b := by
    intro j hj
    induction j with
    | zero =>
      have h1 := hy (P.J X) le_rfl (by omega) rfl
      have h2 := hleg (P.J X + 1 + 1) (by omega) (by omega) (by omega)
      change t.st (t.st b1 (χ (P.J X + 1))) (χ (P.J X + 1 + 1)) = b
      rw [h2]; exact ((p3 _ (mem_col _)).resolve_left h1).1
    | succ j ih =>
      have h1 := hy (P.J X + 2 * (j + 1)) (by omega) (by omega) (by omega)
      have h2 := hleg (P.J X + 2 * (j + 1) + 1 + 1) (by omega) (by omega) (by omega)
      rw [show 2 * (j + 1 + 1) = 2 * (j + 1) + 2 by omega, ← range'_append_1, map_append, Tab.go_append, ih (by omega)]
      change t.st (t.st b (χ (P.J X + 1 + 2 * (j + 1)))) (χ (P.J X + 1 + 2 * (j + 1) + 1)) = b
      rw [show P.J X + 1 + 2 * (j + 1) = P.J X + 2 * (j + 1) + 1 by omega, h2]; exact ((p3 _ (mem_col _)).resolve_left h1).2
  have ht := chkF_sound (ψ := fun c => χ (P.lab n c)) (rel_sound hP hX hn hχ hpar (by omega)) ord [P.l + 9, P.fst] ks L Ms b
    (by rw [hV.steps]; exact hV.tail) (by
      have : P.lab n P.fst = 0 := by unfold fst lab; split_ifs <;> omega
      simp only [map_cons, map_nil, this, lab_hub, hχ.c0]; exact p2)
  rw [hV.letters] at ht
  have htl : (range' (P.a + n + 1) (P.l + 3 - P.a)).map χ = P.tailRing.map fun c => χ (P.lab n c) := by
    unfold tailRing
    refine ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [length_map, length_range'] at h1
    simp only [getElem_map, getElem_range']
    congr 1; unfold lab; split_ifs <;> omega
  have hw : (range (P.k n)).map χ = (range (P.J X + 1)).map χ ++ ((range' (P.J X + 1) (2 * (m + 1))).map χ ++
      (range' (P.a + n + 1) (P.l + 3 - P.a)).map χ) := by
    rw [show P.a + n + 1 = P.J X + 1 + 2 * (m + 1) by omega, ← map_append, ← map_append, range'_append_1, range_eq_range', range_eq_range', show P.k n = P.J X + 1 + (2 * (m + 1) + (P.l + 3 - P.a)) by unfold k; omega,
      ← range'_append_1 (s := 0), Nat.zero_add]
  obtain ⟨s, hs, hr⟩ := run_of_mem p1
  refine ⟨s, hs, f, contains_iff_mem.1 hV.fin.1, ?_⟩
  rw [hw, run_append]
  refine ⟨b1, hr, ?_⟩
  have hgo : t.go b1 ((range' (P.J X + 1) (2 * (m + 1))).map χ ++ (range' (P.a + n + 1) (P.l + 3 - P.a)).map χ) = f := by
    rw [Tab.go_append, loop m le_rfl, htl]; exact ht
  have := Tab.run hV.tab _ b1 (by rw [hgo]; exact hV.fin.2)
  rwa [hgo] at this

end

end Piece

end Fam

module

public import FCT.Bulk.GluePlan
public import FCT.Bulk.Link

@[expose] public section

/-!
# Completeness of the gluing

The soundness side (`GluePlan`) shows that every glued word comes from a coloring. Here is the
converse, for contract colorings: if every edge the plan glues is an edge that a coloring
`col` respects (a list `R` of allowed face pairs), then the boundary word of `col` survives every
step. A face may be glued again although it is already on the boundary (this is how contracted
faces that meet the ring twice are handled): completeness needs no freshness.
-/

namespace FCT.Bulk

open Glue

/-! ### Transports keep the words they move -/

theorem fromDigits_upd0 (f : ℕ → ℕ) {p W : ℕ} (hp : p < W) (a : ℕ) :
    fromDigits (Function.update f p a) W = fromDigits (Function.update f p 0) W + a * 3 ^ p := by
  have e := fromDigits_update (Function.update f p 0) p a W hp
  rw [Function.update_idem, Function.update_self] at e
  omega

theorem fromDigits_upd2 (f : ℕ → ℕ) {p q W : ℕ} (hp : p < W) (hq : q < W) (hpq : p ≠ q) (a b : ℕ) :
    fromDigits (Function.update (Function.update f p a) q b) W =
      fromDigits (Function.update (Function.update f p 0) q 0) W + a * 3 ^ p + b * 3 ^ q := by
  rw [fromDigits_upd0 _ hq b, Function.update_comm hpq a 0 f, fromDigits_upd0 _ hp a,
    ← Function.update_comm hpq 0 0 f]

theorem digit_eq_self (w0 : ℕ) {p q : ℕ} :
    Function.update (Function.update (fun r => digit w0 r) p (digit w0 p)) q (digit w0 q) =
      fun r => digit w0 r := by
  rw [Function.update_eq_self, Function.update_eq_self]

/-- The word moved by a two-slot transport is in its image. -/
theorem gmv_mem {W p a q b a' b' S w0 : ℕ} (hW : W ≤ 40) (hp : p < W) (hq : q < W) (hpq : p ≠ q)
    (ha : a < 3) (hb : b < 3) (hS : S.testBit w0 = true) (hlt : w0 < 3 ^ W)
    (hdp : digit w0 p = a) (hdq : digit w0 q = b) :
    (gmv W p a q b a' b' S).testBit
      (fromDigits (Function.update (Function.update (fun r => digit w0 r) p a') q b') W) = true := by
  have e0 := fromDigits_digit hlt
  have e1 := fromDigits_upd2 (fun r => digit w0 r) hp hq hpq a' b'
  have e2 := fromDigits_upd2 (fun r => digit w0 r) hp hq hpq (digit w0 p) (digit w0 q)
  rw [digit_eq_self w0, e0, hdp, hdq] at e2
  set X := fromDigits (Function.update (Function.update (fun r => digit w0 r) p 0) q 0) W
  rw [e1]
  unfold gmv
  change ((S &&& plane W p a &&& plane W q b) >>> (a * 3 ^ p + b * 3 ^ q) <<<
    (a' * 3 ^ p + b' * 3 ^ q)).testBit (X + a' * 3 ^ p + b' * 3 ^ q) = true
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight]
  refine ⟨by omega, ?_⟩
  rw [show a * 3 ^ p + b * 3 ^ q + (X + a' * 3 ^ p + b' * 3 ^ q - (a' * 3 ^ p + b' * 3 ^ q)) = w0
    by omega]
  rw [Nat.testBit_and, Nat.testBit_and, testBit_plane hW hp ha, testBit_plane hW hq hb]
  simp [hS, hlt, hdp, hdq]

/-- The same for a one-slot transport. -/
theorem gmv1_mem {W p a a' S w0 : ℕ} (hW : W ≤ 40) (hp : p < W) (ha : a < 3)
    (hS : S.testBit w0 = true) (hlt : w0 < 3 ^ W) (hdp : digit w0 p = a) :
    (gmv1 W p a a' S).testBit (fromDigits (Function.update (fun r => digit w0 r) p a') W) = true := by
  have e0 := fromDigits_digit hlt
  have e1 := fromDigits_upd0 (fun r => digit w0 r) hp a'
  have e2 := fromDigits_upd0 (fun r => digit w0 r) hp (digit w0 p)
  rw [Function.update_eq_self, e0, hdp] at e2
  set X := fromDigits (Function.update (fun r => digit w0 r) p 0) W
  rw [e1]
  unfold gmv1
  change ((S &&& plane W p a) >>> (a * 3 ^ p) <<< (a' * 3 ^ p)).testBit (X + a' * 3 ^ p) = true
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight]
  refine ⟨by omega, ?_⟩
  rw [show a * 3 ^ p + (X + a' * 3 ^ p - a' * 3 ^ p) = w0 by omega]
  rw [Nat.testBit_and, testBit_plane hW hp ha]
  simp [hS, hlt, hdp]

theorem testBit_foldl_lor_mem {α : Type} (F : α → ℕ) (w : ℕ) :
    ∀ (l : List α) (z : ℕ) (x : α), x ∈ l → (F x).testBit w = true →
      (l.foldl (fun acc x => Nat.lor acc (F x)) z).testBit w = true := by
  have keep : ∀ (l : List α) (z : ℕ), z.testBit w = true →
      (l.foldl (fun acc x => Nat.lor acc (F x)) z).testBit w = true := by
    intro l
    induction l with
    | nil => intro z h; exact h
    | cons y l ih =>
      intro z h
      apply ih
      change (z ||| F y).testBit w = true
      rw [Nat.testBit_or, h]; rfl
  intro l
  induction l with
  | nil => intro z x hx; simp at hx
  | cons y l ih =>
    intro z x hx hF
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [List.foldl_cons]
      refine keep l _ ?_
      change (z ||| F x).testBit w = true
      rw [Nat.testBit_or, hF, Bool.or_true]
    · exact ih _ x hx hF

theorem pairs_lt {ab : ℕ × ℕ} (hab : ab ∈ pairs) :
    ab.1 - 1 < 3 ∧ ab.2 - 1 < 3 ∧ (ab.1 ^^^ ab.2) - 1 < 3 := by
  rcases pairs_cases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem stepY_mem {W p p2 S w0 : ℕ} {ab : ℕ × ℕ} (hW : W ≤ 40) (hp : p < W) (hp2 : p2 < W)
    (hne : p ≠ p2) (hS : S.testBit w0 = true) (hlt : w0 < 3 ^ W) (hab : ab ∈ pairs)
    (hdp : digit w0 p = ab.1 - 1) (hdp2 : digit w0 p2 = 0) :
    (stepY W p p2 S).testBit (fromDigits (Function.update (Function.update (fun r => digit w0 r)
      p (ab.2 - 1)) p2 ((ab.1 ^^^ ab.2) - 1)) W) = true := by
  unfold stepY
  exact testBit_foldl_lor_mem _ _ pairs 0 ab hab
    (gmv_mem hW hp hp2 hne (pairs_lt hab).1 (by norm_num) hS hlt hdp hdp2)

theorem stepH_mem {W p p2 S w0 : ℕ} {ab : ℕ × ℕ} (hW : W ≤ 40) (hp : p < W) (hp2 : p2 < W)
    (hne : p ≠ p2) (hS : S.testBit w0 = true) (hlt : w0 < 3 ^ W) (hab : ab ∈ pairs)
    (hdp : digit w0 p = ab.1 - 1) (hdp2 : digit w0 p2 = ab.2 - 1) :
    (stepH W p p2 S).testBit (fromDigits (Function.update (Function.update (fun r => digit w0 r)
      p ((ab.1 ^^^ ab.2) - 1)) p2 0) W) = true := by
  unfold stepH
  exact testBit_foldl_lor_mem _ _ pairs 0 ab hab
    (gmv_mem hW hp hp2 hne (pairs_lt hab).1 (pairs_lt hab).2.1 hS hlt hdp hdp2)

theorem swapS_mem {W p q S w0 : ℕ} (hW : W ≤ 40) (hp : p < W) (hq : q < W) (hne : p ≠ q)
    (hS : S.testBit w0 = true) (hlt : w0 < 3 ^ W) :
    (swapS W p q S).testBit (fromDigits (Function.update (Function.update (fun r => digit w0 r)
      p (digit w0 q)) q (digit w0 p)) W) = true := by
  unfold swapS
  have hc : (digit w0 p, digit w0 q) ∈ codes9 := by
    have h1 := digit_lt w0 p; have h2 := digit_lt w0 q
    simp only [codes9, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false]
    omega
  exact testBit_foldl_lor_mem _ _ codes9 0 _ hc
    (gmv_mem hW hp hq hne (digit_lt w0 p) (digit_lt w0 q) hS hlt rfl rfl)

theorem proj_mem {W q S w0 : ℕ} (hW : W ≤ 40) (hq : q < W) (hS : S.testBit w0 = true)
    (hlt : w0 < 3 ^ W) :
    (proj W q S).testBit (fromDigits (Function.update (fun r => digit w0 r) q 0) W) = true := by
  unfold proj
  have h := gmv1_mem (a' := 0) hW hq (digit_lt w0 q) hS hlt rfl
  change (gmv1 W q 0 0 S ||| (gmv1 W q 1 0 S ||| gmv1 W q 2 0 S)).testBit _ = true
  rw [Nat.testBit_or, Nat.testBit_or]
  have := digit_lt w0 q
  rcases (show digit w0 q = 0 ∨ digit w0 q = 1 ∨ digit w0 q = 2 by omega) with e | e | e <;>
    rw [e] at h <;> simp [h]

theorem deadFrom_mem {W : ℕ} (hW : W ≤ 40) {w : ℕ} (hlt : w < 3 ^ W) :
    ∀ f q, (∀ r, q ≤ r → r < W → digit w r = 0) → (deadFrom W f q).testBit w = true
  | 0, q, _ => by simp only [deadFrom, testBit_ones, decide_eq_true_eq]; exact hlt
  | f + 1, q, h => by
    simp only [deadFrom]
    cases hc : Nat.ble W q with
    | true => simp only [testBit_ones, decide_eq_true_eq]; exact hlt
    | false =>
      have hqW : q < W := by
        have : ¬ W ≤ q := fun h' => by rw [Nat.ble_eq_true_of_le h'] at hc; exact absurd hc (by simp)
        omega
      change (plane W q 0 &&& deadFrom W f (q + 1)).testBit w = true
      rw [Nat.testBit_and, testBit_plane hW hqW (by norm_num),
        deadFrom_mem hW hlt f (q + 1) (fun r h1 h2 => h r (by omega) h2)]
      simp [hlt, h q le_rfl hqW]

theorem init_mem {W w : ℕ} {ab : ℕ × ℕ} (hW : W ≤ 40) (h3 : 3 ≤ W) (hab : ab ∈ pairs)
    (hlt : w < 3 ^ W) (hdead : ∀ r, 3 ≤ r → r < W → digit w r = 0) (h0 : digit w 0 = ab.1 - 1)
    (h1 : digit w 1 = ab.2 - 1) (h2 : digit w 2 = (ab.1 ^^^ ab.2) - 1) :
    (init W).testBit w = true := by
  unfold init
  have hl := pairs_lt hab
  refine testBit_foldl_lor_mem _ _ pairs 0 ab hab ?_
  change (deadFrom W W 3 &&& plane W 0 (ab.1 - 1) &&& plane W 1 (ab.2 - 1) &&&
    plane W 2 ((ab.1 ^^^ ab.2) - 1)).testBit w = true
  simp only [Nat.testBit_and, testBit_plane hW (show 0 < W by omega) hl.1,
    testBit_plane hW (show 1 < W by omega) hl.2.1, testBit_plane hW (show 2 < W by omega) hl.2.2,
    deadFrom_mem hW hlt W 3 hdead]
  simp [hlt, h0, h1, h2]

/-! ### The completeness plan -/

/-- `a`–`b` is an allowed edge (either orientation). -/
def inR (R : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  R.any (fun e => (e.1 == a && e.2 == b) || (e.1 == b && e.2 == a))

def okYc (R : List (ℕ × ℕ)) (W : ℕ) (s : PSt) (p p2 x : ℕ) : Bool :=
  decide (p < W) && decide (p2 < W) && (p != p2) && s.lv p && !s.lv p2 &&
  inR R (s.bd p).1 x && inR R x (s.bd p).2

def okHc (R : List (ℕ × ℕ)) (W : ℕ) (s : PSt) (p p2 : ℕ) : Bool :=
  decide (p < W) && decide (p2 < W) && (p != p2) && s.lv p && s.lv p2 &&
  ((s.bd p).2 == (s.bd p2).1) && inR R (s.bd p).1 (s.bd p2).2

def cpsim (R : List (ℕ × ℕ)) (W : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → PSt → Option PSt
  | [], _, s => some s
  | (t, p, p2) :: L, xs, s =>
    match t with
    | 0 => match xs with
      | [] => none
      | x :: xs' => if okYc R W s p p2 x then cpsim R W L xs' (doY s p p2 x) else none
    | 1 => if okHc R W s p p2 then cpsim R W L xs (doH s p p2) else none
    | _ => none

/-- Final state: the ring edges, between the (merged) faces `mu i`, in slots `0 … k-1`. -/
def cfinOK (mu : List ℕ) (W k : ℕ) (s : PSt) : Bool :=
  (List.range W).all (fun q => s.lv q == decide (q < k)) &&
  (List.range k).all (fun q =>
    ((s.bd q).1 == Dred.get mu q && (s.bd q).2 == Dred.get mu ((q + 1) % k)) ||
    ((s.bd q).2 == Dred.get mu q && (s.bd q).1 == Dred.get mu ((q + 1) % k)))

/-- The boundary word of a face coloring. -/
def wordOf (W : ℕ) (s : PSt) (col : ℕ → ℕ) : ℕ :=
  fromDigits (fun q => if s.lv q then (col (s.bd q).1 ^^^ col (s.bd q).2) - 1 else 0) W

def LiveR (R : List (ℕ × ℕ)) (W : ℕ) (s : PSt) : Prop :=
  ∀ q < W, s.lv q = true → inR R (s.bd q).1 (s.bd q).2 = true

/-- Completeness invariant: the word of every coloring that respects `R` is in the set. -/
def CInv (R : List (ℕ × ℕ)) (W S : ℕ) (s : PSt) : Prop :=
  LiveR R W s ∧ ∀ col : ℕ → ℕ, (∀ x, col x < 4) → (∀ e ∈ R, col e.1 ≠ col e.2) →
    S.testBit (wordOf W s col) = true

theorem inR_ne {R : List (ℕ × ℕ)} {col : ℕ → ℕ} (hR : ∀ e ∈ R, col e.1 ≠ col e.2) {a b : ℕ}
    (h : inR R a b = true) : col a ≠ col b := by
  simp only [inR, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨e, he, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · rw [← h1, ← h2]; exact hR e he
  · rw [← h1, ← h2]; exact Ne.symm (hR e he)

theorem xm1_lt {x y : ℕ} (hx : x < 4) (hy : y < 4) : (x ^^^ y) - 1 < 3 := by
  have := xor_lt4 hx hy; omega

theorem wordOf_lt (W : ℕ) (s : PSt) {col : ℕ → ℕ} (c4 : ∀ x, col x < 4) : wordOf W s col < 3 ^ W :=
  fromDigits_lt _ (fun q => by split_ifs <;> [exact xm1_lt (c4 _) (c4 _); norm_num]) W

theorem digit_wordOf (W : ℕ) (s : PSt) {col : ℕ → ℕ} (c4 : ∀ x, col x < 4) {q : ℕ} (hq : q < W) :
    digit (wordOf W s col) q = if s.lv q then (col (s.bd q).1 ^^^ col (s.bd q).2) - 1 else 0 :=
  digit_fromDigits _ (fun q => by split_ifs <;> [exact xm1_lt (c4 _) (c4 _); norm_num]) W q hq

theorem xor_ge1 {x y : ℕ} (hx : x < 4) (hy : y < 4) (h : x ≠ y) : 1 ≤ x ^^^ y := by
  have H : ∀ a b : Fin 4, a ≠ b → 1 ≤ a.val ^^^ b.val := by decide
  exact H ⟨x, hx⟩ ⟨y, hy⟩ (fun e => h (congrArg Fin.val e))

theorem pairs_mem {a b : ℕ} (ha : 1 ≤ a) (ha4 : a < 4) (hb : 1 ≤ b) (hb4 : b < 4) (hab : a ≠ b) :
    (a, b) ∈ pairs := by
  interval_cases a <;> interval_cases b <;> simp_all [pairs]

theorem xor_y : ∀ u v x : Fin 4, (u.val ^^^ v.val) ^^^ (u.val ^^^ x.val) = x.val ^^^ v.val := by
  decide

theorem xor_h : ∀ u v w : Fin 4, (u.val ^^^ v.val) ^^^ (v.val ^^^ w.val) = u.val ^^^ w.val := by
  decide

/-! ### The invariant along the plan -/

theorem inv_initc {R : List (ℕ × ℕ)} {W : ℕ} (hW : W ≤ 40) (h3 : 3 ≤ W) {x0 x1 x2 : ℕ}
    (h01 : inR R x0 x1 = true) (h12 : inR R x1 x2 = true) (h20 : inR R x2 x0 = true) :
    CInv R W (init W) (pinit x0 x1 x2) := by
  refine ⟨fun q hq hl => ?_, fun col c4 cR => ?_⟩
  · simp only [pinit, decide_eq_true_eq] at hl ⊢
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;> simpa
  · have n01 := inR_ne cR h01; have n12 := inR_ne cR h12; have n20 := inR_ne cR h20
    have hab : (col x0 ^^^ col x1, col x1 ^^^ col x2) ∈ pairs := by
      refine pairs_mem (xor_ge1 (c4 _) (c4 _) n01) (xor_lt4 (c4 _) (c4 _))
        (xor_ge1 (c4 _) (c4 _) n12) (xor_lt4 (c4 _) (c4 _)) ?_
      intro e
      have := xor_h ⟨col x0, c4 _⟩ ⟨col x1, c4 _⟩ ⟨col x2, c4 _⟩
      simp only at this
      rw [e, Nat.xor_self] at this
      exact absurd this.symm (by have := xor_ge1 (c4 x0) (c4 x2) (Ne.symm n20); omega)
    apply init_mem hW h3 hab (wordOf_lt W _ c4)
    · intro r h1 h2
      rw [digit_wordOf W _ c4 h2]; simp [pinit]; omega
    · rw [digit_wordOf W _ c4 (by omega)]; simp [pinit]
    · rw [digit_wordOf W _ c4 (by omega)]; simp [pinit]
    · rw [digit_wordOf W _ c4 (by omega)]
      simp only [pinit, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_false,
        ite_true, show (2 : ℕ) < 3 by omega, decide_true]
      rw [xor_h ⟨col x0, c4 _⟩ ⟨col x1, c4 _⟩ ⟨col x2, c4 _⟩, Nat.xor_comm]

theorem inv_Yc {R : List (ℕ × ℕ)} {W S p p2 x : ℕ} {s : PSt} (hW : W ≤ 40)
    (hok : okYc R W s p p2 x = true) (hI : CInv R W S s) : CInv R W (stepY W p p2 S) (doY s p p2 x) := by
  simp only [okYc, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨⟨hp, hp2⟩, hne⟩, hlp⟩, hlp2⟩, hux⟩, hxv⟩ := hok
  obtain ⟨hL, hC⟩ := hI
  refine ⟨fun q hq hl => ?_, fun col c4 cR => ?_⟩
  · by_cases e2 : q = p2
    · subst e2; simp only [doY, Function.update_self]; exact hxv
    · by_cases e1 : q = p
      · subst e1; simp only [doY, Function.update_of_ne e2, Function.update_self]; exact hux
      · simp only [doY, Function.update_of_ne e2, Function.update_of_ne e1] at hl ⊢
        exact hL q hq hl
  · set u := (s.bd p).1; set v := (s.bd p).2
    have nuv := inR_ne cR (hL p hp hlp)
    have nux := inR_ne cR hux; have nxv := inR_ne cR hxv
    set w0 := wordOf W s col
    have hS := hC col c4 cR
    have hab : (col u ^^^ col v, col u ^^^ col x) ∈ pairs := by
      refine pairs_mem (xor_ge1 (c4 _) (c4 _) nuv) (xor_lt4 (c4 _) (c4 _))
        (xor_ge1 (c4 _) (c4 _) nux) (xor_lt4 (c4 _) (c4 _)) ?_
      intro e
      have := xor_y ⟨col u, c4 _⟩ ⟨col v, c4 _⟩ ⟨col x, c4 _⟩
      simp only at this
      rw [e, Nat.xor_self] at this
      exact absurd this.symm (by have := xor_ge1 (c4 _) (c4 _) nxv; omega)
    have hdp : digit w0 p = (col u ^^^ col v) - 1 := by
      rw [digit_wordOf W s c4 hp, ite_eq_left hlp]
    have hdp2 : digit w0 p2 = 0 := by rw [digit_wordOf W s c4 hp2, ite_eq_right (by simp [hlp2])]
    have h := stepY_mem hW hp hp2 hne hS (wordOf_lt W s c4) hab hdp hdp2
    convert h using 2
    unfold wordOf
    apply fromDigits_congr
    intro q hq
    by_cases e2 : q = p2
    · subst e2
      simp only [doY, Function.update_self, ite_true]
      rw [xor_y ⟨col u, c4 _⟩ ⟨col v, c4 _⟩ ⟨col x, c4 _⟩]
    · by_cases e1 : q = p
      · subst e1
        simp only [doY, Function.update_of_ne e2, Function.update_self, hlp, ite_true]
        try rfl
      · simp only [doY, Function.update_of_ne e2, Function.update_of_ne e1]
        exact (digit_wordOf W s c4 hq).symm

theorem inv_Hc {R : List (ℕ × ℕ)} {W S p p2 : ℕ} {s : PSt} (hW : W ≤ 40)
    (hok : okHc R W s p p2 = true) (hI : CInv R W S s) : CInv R W (stepH W p p2 S) (doH s p p2) := by
  simp only [okHc, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hp, hp2⟩, hne⟩, hlp⟩, hlp2⟩, hsh⟩, huw⟩ := hok
  obtain ⟨hL, hC⟩ := hI
  refine ⟨fun q hq hl => ?_, fun col c4 cR => ?_⟩
  · by_cases e2 : q = p2
    · subst e2; simp [doH] at hl
    · by_cases e1 : q = p
      · subst e1; simp only [doH, Function.update_self]; exact huw
      · simp only [doH, Function.update_of_ne e2, Function.update_of_ne e1] at hl ⊢
        exact hL q hq hl
  · set u := (s.bd p).1; set v := (s.bd p).2; set w := (s.bd p2).2
    have hv2 : (s.bd p2).1 = v := hsh.symm
    have nuv := inR_ne cR (hL p hp hlp)
    have nvw : col v ≠ col w := by have := inR_ne cR (hL p2 hp2 hlp2); rwa [hv2] at this
    have nuw := inR_ne cR huw
    set w0 := wordOf W s col
    have hS := hC col c4 cR
    have hab : (col u ^^^ col v, col v ^^^ col w) ∈ pairs := by
      refine pairs_mem (xor_ge1 (c4 _) (c4 _) nuv) (xor_lt4 (c4 _) (c4 _))
        (xor_ge1 (c4 _) (c4 _) nvw) (xor_lt4 (c4 _) (c4 _)) ?_
      intro e
      have := xor_h ⟨col u, c4 _⟩ ⟨col v, c4 _⟩ ⟨col w, c4 _⟩
      simp only at this
      rw [e, Nat.xor_self] at this
      exact absurd this.symm (by have := xor_ge1 (c4 _) (c4 _) nuw; omega)
    have hdp : digit w0 p = (col u ^^^ col v) - 1 := by
      rw [digit_wordOf W s c4 hp, ite_eq_left hlp]
    have hdp2 : digit w0 p2 = (col v ^^^ col w) - 1 := by
      rw [digit_wordOf W s c4 hp2, ite_eq_left hlp2, hv2]
    have h := stepH_mem hW hp hp2 hne hS (wordOf_lt W s c4) hab hdp hdp2
    convert h using 2
    unfold wordOf
    apply fromDigits_congr
    intro q hq
    by_cases e2 : q = p2
    · subst e2
      simp [doH]
    · by_cases e1 : q = p
      · subst e1
        simp only [doH, Function.update_of_ne e2, Function.update_self, hlp, ite_true]
        rw [xor_h ⟨col u, c4 _⟩ ⟨col v, c4 _⟩ ⟨col w, c4 _⟩]
      · simp only [doH, Function.update_of_ne e2, Function.update_of_ne e1]
        exact (digit_wordOf W s c4 hq).symm

theorem inv_Sc {R : List (ℕ × ℕ)} {W S p q : ℕ} {s : PSt} (hW : W ≤ 40) (hp : p < W) (hq : q < W)
    (hne : p ≠ q) (hI : CInv R W S s) : CInv R W (swapS W p q S) (doS s p q) := by
  obtain ⟨hL, hC⟩ := hI
  refine ⟨fun r hr hl => ?_, fun col c4 cR => ?_⟩
  · by_cases eq : r = q
    · subst eq; simp only [doS, Function.update_self] at hl ⊢; exact hL p hp hl
    · by_cases ep : r = p
      · subst ep
        simp only [doS, Function.update_of_ne eq, Function.update_self] at hl ⊢; exact hL q hq hl
      · simp only [doS, Function.update_of_ne eq, Function.update_of_ne ep] at hl ⊢
        exact hL r hr hl
  · have h := swapS_mem hW hp hq hne (hC col c4 cR) (wordOf_lt W s c4)
    convert h using 2
    unfold wordOf
    apply fromDigits_congr
    intro r hr
    by_cases eq : r = q
    · subst eq; simp only [doS, Function.update_self]; exact (digit_wordOf W s c4 hp).symm
    · by_cases ep : r = p
      · subst ep
        simp only [doS, Function.update_of_ne eq, Function.update_self]
        exact (digit_wordOf W s c4 hq).symm
      · simp only [doS, Function.update_of_ne eq, Function.update_of_ne ep]
        exact (digit_wordOf W s c4 hr).symm

theorem inv_cpsim {R : List (ℕ × ℕ)} {W : ℕ} (hW : W ≤ 40) :
    ∀ (ops : List (ℕ × ℕ × ℕ)) (xs : List ℕ) (s s' : PSt) (S : ℕ),
      CInv R W S s → cpsim R W ops xs s = some s' → CInv R W (run W ops S) s'
  | [], _, s, s', S, hI, h => by
    simp only [cpsim, Option.some.injEq] at h; subst h; exact hI
  | (t, p, p2) :: L, xs, s, s', S, hI, h => by
    simp only [cpsim] at h
    rcases t with _ | _ | t
    · rcases xs with _ | ⟨x, xs'⟩
      · exact absurd h (by simp)
      · simp only at h
        split_ifs at h with hok
        exact inv_cpsim hW L xs' _ s' _ (inv_Yc hW hok hI) h
    · simp only at h
      split_ifs at h with hok
      exact inv_cpsim hW L xs _ s' _ (inv_Hc hW hok hI) h
    · exact absurd h (by simp)

theorem inv_cpswaps {R : List (ℕ × ℕ)} {W : ℕ} (hW : W ≤ 40) :
    ∀ (sw : List (ℕ × ℕ)) (s s' : PSt) (S : ℕ),
      CInv R W S s → pswaps W sw s = some s' → CInv R W (swaps W sw S) s'
  | [], s, s', S, hI, h => by
    simp only [pswaps, Option.some.injEq] at h; subst h; exact hI
  | (p, q) :: L, s, s', S, hI, h => by
    simp only [pswaps] at h
    split_ifs at h with hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
    exact inv_cpswaps hW L _ s' _ (inv_Sc hW hok.1.1 hok.1.2 hok.2 hI) h

end FCT.Bulk

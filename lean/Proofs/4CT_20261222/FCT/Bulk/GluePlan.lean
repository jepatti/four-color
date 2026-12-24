module

public import FCT.Bulk.GlueSem
public import FCT.DredX

@[expose] public section

/-!
# The gluing plan and why good words are good

A plan names the faces that sit on the boundary edges in each slot (`PSt`), and the edges glued so
far. `psim` replays the gluing steps symbolically and checks their preconditions. The invariant
`GInv`: every word of the current set is the list of boundary digits of a coloring that is proper
on every glued edge. At the end the slots `0 … k-1` hold the ring edges, every face pair of the
configuration is a glued edge, and so every word of the good set comes from a coloring of the
configuration.
-/

namespace FCT.Bulk

open Glue

/-- Symbolic gluing state. -/
structure PSt where
  bd : ℕ → ℕ × ℕ
  lv : ℕ → Bool
  E : List (ℕ × ℕ)

def okY (W : ℕ) (s : PSt) (p p2 x : ℕ) : Bool :=
  decide (p < W) && decide (p2 < W) && (p != p2) && s.lv p && !s.lv p2 &&
  s.E.all (fun e => e.1 != x && e.2 != x) &&
  (List.range W).all (fun q => !s.lv q || ((s.bd q).1 != x && (s.bd q).2 != x))

def doY (s : PSt) (p p2 x : ℕ) : PSt :=
  ⟨Function.update (Function.update s.bd p ((s.bd p).1, x)) p2 (x, (s.bd p).2),
   Function.update s.lv p2 true, ((s.bd p).1, x) :: (x, (s.bd p).2) :: s.E⟩

def okH (W : ℕ) (s : PSt) (p p2 : ℕ) : Bool :=
  decide (p < W) && decide (p2 < W) && (p != p2) && s.lv p && s.lv p2 && ((s.bd p).2 == (s.bd p2).1)

def doH (s : PSt) (p p2 : ℕ) : PSt :=
  ⟨Function.update s.bd p ((s.bd p).1, (s.bd p2).2), Function.update s.lv p2 false,
   ((s.bd p).1, (s.bd p2).2) :: s.E⟩

/-- the face `v` between the slots `p` and `p2` gives way to the new face `x` -/
def okX (W : ℕ) (s : PSt) (p p2 x : ℕ) : Bool :=
  decide (p < W) && decide (p2 < W) && (p != p2) && s.lv p && s.lv p2 && ((s.bd p).2 == (s.bd p2).1) &&
  s.E.all (fun e => e.1 != x && e.2 != x) &&
  (List.range W).all (fun q => !s.lv q || ((s.bd q).1 != x && (s.bd q).2 != x))

def doX (s : PSt) (p p2 x : ℕ) : PSt :=
  ⟨Function.update (Function.update s.bd p ((s.bd p).1, x)) p2 (x, (s.bd p2).2), s.lv,
   ((s.bd p).1, x) :: (x, (s.bd p2).2) :: ((s.bd p).2, x) :: s.E⟩

def doS (s : PSt) (p q : ℕ) : PSt :=
  ⟨Function.update (Function.update s.bd p (s.bd q)) q (s.bd p),
   Function.update (Function.update s.lv p (s.lv q)) q (s.lv p), s.E⟩

def psim (W : ℕ) : List (ℕ × ℕ × ℕ) → List ℕ → PSt → Option PSt
  | [], _, s => some s
  | (t, p, p2) :: L, xs, s =>
    match t with
    | 0 => match xs with
      | [] => none
      | x :: xs' => if okY W s p p2 x then psim W L xs' (doY s p p2 x) else none
    | 1 => if okH W s p p2 then psim W L xs (doH s p p2) else none
    | _ => match xs with
      | [] => none
      | x :: xs' => if okX W s p p2 x then psim W L xs' (doX s p p2 x) else none

def pswaps (W : ℕ) : List (ℕ × ℕ) → PSt → Option PSt
  | [], s => some s
  | (p, q) :: L, s =>
    if decide (p < W) && decide (q < W) && (p != q) then pswaps W L (doS s p q) else none

def pinit (x0 x1 x2 : ℕ) : PSt :=
  ⟨fun q => if q = 0 then (x0, x1) else if q = 1 then (x1, x2) else if q = 2 then (x2, x0) else (0, 0),
   fun q => decide (q < 3), [(x0, x1), (x1, x2), (x2, x0)]⟩

/-- The final state: ring edges in slots `0 … k-1`, every face pair glued. -/
def finOK (prs : List (ℕ × ℕ)) (W k : ℕ) (s : PSt) : Bool :=
  (List.range W).all (fun q => s.lv q == decide (q < k)) &&
  (List.range k).all (fun q => ((s.bd q).1 == q && (s.bd q).2 == (q + 1) % k) ||
    ((s.bd q).2 == q && (s.bd q).1 == (q + 1) % k)) &&
  prs.all (fun pq => decide (pq.1 < pq.2) && s.E.any (fun e => e == pq || e == (pq.2, pq.1)))

def planOK (prs : List (ℕ × ℕ)) (W k : ℕ) (ops : List (ℕ × ℕ × ℕ)) (xs : List ℕ)
    (sw : List (ℕ × ℕ)) : Bool :=
  decide (3 ≤ W) && decide (W ≤ 40) && decide (2 ≤ k) && decide (k ≤ W) &&
  match xs with
  | x0 :: x1 :: x2 :: xs' =>
    (x0 != x1) && (x0 != x2) && (x1 != x2) &&
    match psim W ops xs' (pinit x0 x1 x2) with
    | some s => match pswaps W sw s with
      | some s' => finOK prs W k s'
      | none => false
    | none => false
  | _ => false

/-- Every word is the boundary digit list of a coloring proper on the glued edges. -/
def GInv (W S : ℕ) (s : PSt) : Prop :=
  ∀ w, S.testBit w = true → w < 3 ^ W ∧ ∃ col : ℕ → ℕ, (∀ x, col x < 4) ∧
    (∀ e ∈ s.E, col e.1 ≠ col e.2) ∧
    ∀ q < W, (s.lv q = true → digit w q + 1 = col (s.bd q).1 ^^^ col (s.bd q).2) ∧
      (s.lv q = false → digit w q = 0)

theorem pairs_cases {ab : ℕ × ℕ} (h : ab ∈ pairs) :
    ab = (1, 2) ∨ ab = (1, 3) ∨ ab = (2, 1) ∨ ab = (2, 3) ∨ ab = (3, 1) ∨ ab = (3, 2) := by
  simpa [pairs] using h

theorem upd_lt {f : ℕ → ℕ} (hf : ∀ r, f r < 3) {p c : ℕ} (hc : c < 3) :
    ∀ r, Function.update f p c r < 3 := by
  intro r; by_cases h : r = p
  · subst h; simp [hc]
  · rw [Function.update_of_ne h]; exact hf r

/-! ### Start -/

theorem inv_init {W : ℕ} (hW : W ≤ 40) (h3 : 3 ≤ W) {x0 x1 x2 : ℕ} (h01 : x0 ≠ x1) (h02 : x0 ≠ x2)
    (h12 : x1 ≠ x2) : GInv W (init W) (pinit x0 x1 x2) := by
  intro w hw
  obtain ⟨hlt, hdead, ab, hab, d0, d1, d2⟩ := init_spec hW h3 hw
  set col : ℕ → ℕ := fun x => if x = x0 then 0 else if x = x1 then ab.1 else
    if x = x2 then ab.1 ^^^ ab.2 else 0 with hcol
  have c0 : col x0 = 0 := by simp [hcol]
  have c1 : col x1 = ab.1 := by simp [hcol, Ne.symm h01]
  have c2 : col x2 = ab.1 ^^^ ab.2 := by simp [hcol, Ne.symm h02, Ne.symm h12]
  have hpc := pairs_cases hab
  refine ⟨hlt, col, ?_, ?_, ?_⟩
  · intro x
    simp only [hcol]
    rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> split_ifs <;> decide
  · intro e he
    simp only [pinit, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp only [c0, c1, c2] <;>
      rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro q hq
    refine ⟨fun hl => ?_, fun hl => ?_⟩
    · simp only [pinit, decide_eq_true_eq] at hl
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
      · have : (pinit x0 x1 x2).bd 0 = (x0, x1) := rfl
        rw [this, d0]; simp only [c0, c1]
        rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · have : (pinit x0 x1 x2).bd 1 = (x1, x2) := rfl
        rw [this, d1]; simp only [c1, c2]
        rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · have : (pinit x0 x1 x2).bd 2 = (x2, x0) := rfl
        rw [this, d2]; simp only [c0, c2]
        rcases hpc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · simp only [pinit, decide_eq_false_iff_not] at hl
      exact hdead q (by omega) hq

/-! ### Steps -/

theorem y_facts {ab : ℕ × ℕ} (hab : ab ∈ pairs) : ∀ cu cv : ℕ, cu < 4 → cv < 4 → cu ^^^ cv = ab.1 →
    cu ≠ cu ^^^ ab.2 ∧ cu ^^^ ab.2 ≠ cv ∧ ab.2 - 1 + 1 = cu ^^^ (cu ^^^ ab.2) ∧
      (ab.1 ^^^ ab.2) - 1 + 1 = (cu ^^^ ab.2) ^^^ cv ∧ ab.1 - 1 < 3 ∧ ab.2 - 1 < 3 ∧
      (ab.1 ^^^ ab.2) - 1 < 3 ∧ cu ^^^ ab.2 < 4 := by
  have H : ∀ a b : ℕ, (a, b) ∈ pairs → ∀ cu cv : Fin 4, cu.val ^^^ cv.val = a →
      cu.val ≠ cu.val ^^^ b ∧ cu.val ^^^ b ≠ cv.val ∧ b - 1 + 1 = cu.val ^^^ (cu.val ^^^ b) ∧
      (a ^^^ b) - 1 + 1 = (cu.val ^^^ b) ^^^ cv.val ∧ a - 1 < 3 ∧ b - 1 < 3 ∧ (a ^^^ b) - 1 < 3 ∧
      cu.val ^^^ b < 4 := by
    intro a b h
    rcases pairs_cases h with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> decide
  intro cu cv hu hv hd
  exact H ab.1 ab.2 hab ⟨cu, hu⟩ ⟨cv, hv⟩ hd

theorem h_facts {ab : ℕ × ℕ} (hab : ab ∈ pairs) : ∀ cu cv cy : ℕ, cu < 4 → cv < 4 → cy < 4 →
    cu ^^^ cv = ab.1 → cv ^^^ cy = ab.2 →
    cu ≠ cy ∧ (ab.1 ^^^ ab.2) - 1 + 1 = cu ^^^ cy ∧ ab.1 - 1 < 3 ∧ ab.2 - 1 < 3 ∧
      (ab.1 ^^^ ab.2) - 1 < 3 := by
  have H : ∀ a b : ℕ, (a, b) ∈ pairs → ∀ cu cv cy : Fin 4, cu.val ^^^ cv.val = a →
      cv.val ^^^ cy.val = b → cu.val ≠ cy.val ∧ (a ^^^ b) - 1 + 1 = cu.val ^^^ cy.val ∧
      a - 1 < 3 ∧ b - 1 < 3 ∧ (a ^^^ b) - 1 < 3 := by
    intro a b h
    rcases pairs_cases h with h | h | h | h | h | h <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h <;> decide
  intro cu cv cy hu hv hy h1 h2
  exact H ab.1 ab.2 hab ⟨cu, hu⟩ ⟨cv, hv⟩ ⟨cy, hy⟩ h1 h2

theorem pairs_ge1 {ab : ℕ × ℕ} (hab : ab ∈ pairs) : 1 ≤ ab.1 := by
  rcases pairs_cases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem inv_Y {W S p p2 x : ℕ} {s : PSt} (hW : W ≤ 40) (hok : okY W s p p2 x = true)
    (hI : GInv W S s) : GInv W (stepY W p p2 S) (doY s p p2 x) := by
  simp only [okY, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨hp, hp2⟩, hne⟩, hlp⟩, hlp2⟩, hE⟩, hB⟩ := hok
  intro w hw
  unfold stepY at hw
  obtain ⟨ab, hab, h⟩ := foldl_lor_zero _ w _ hw
  have hge := pairs_ge1 hab
  have ha1 : ab.1 - 1 < 3 := by rcases pairs_cases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨w0, hS, hlt0, hd0p, hd0p2, rfl⟩ := gmv_spec hW hp hp2 hne ha1 (by norm_num) h
  obtain ⟨-, col, c4, cE, cS⟩ := hI w0 hS
  have hd : col (s.bd p).1 ^^^ col (s.bd p).2 = ab.1 := by
    have := (cS p hp).1 hlp; rw [hd0p] at this; omega
  have hux : (s.bd p).1 ≠ x := by
    rcases hB p hp with h | h
    · rw [hlp] at h; exact absurd h (by simp)
    · exact h.1
  have hvx : (s.bd p).2 ≠ x := by
    rcases hB p hp with h | h
    · rw [hlp] at h; exact absurd h (by simp)
    · exact h.2
  set u := (s.bd p).1 with hu
  set v := (s.bd p).2 with hv
  obtain ⟨f1, f2, f3, f4, -, hb2, hb3, hx4⟩ := y_facts hab _ _ (c4 u) (c4 v) hd
  set f := Function.update (Function.update (fun r => digit w0 r) p (ab.2 - 1)) p2
    ((ab.1 ^^^ ab.2) - 1) with hfdef
  have hf : ∀ r, f r < 3 := upd_lt (upd_lt (fun r => digit_lt w0 r) hb2) hb3
  set col' := Function.update col x (col u ^^^ ab.2) with hcol'
  have cu' : col' u = col u := Function.update_of_ne hux _ _
  have cv' : col' v = col v := Function.update_of_ne hvx _ _
  have cx' : col' x = col u ^^^ ab.2 := Function.update_self _ _ _
  refine ⟨fromDigits_lt _ hf W, col', ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y = x
    · rw [hy, cx']; exact hx4
    · simp only [hcol', Function.update_apply, ite_eq_right hy]; exact c4 y
  · intro e he
    simp only [doY, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · rw [cu', cx']; exact f1
    · rw [cv', cx']; exact f2
    · have := hE e he
      simp only [hcol', Function.update_apply, ite_eq_right this.1, ite_eq_right this.2]; exact cE e he
  · intro q hq
    rw [digit_upd hf hq]
    by_cases hq2 : q = p2
    · subst hq2
      simp only [doY, Function.update_self, hfdef]
      refine ⟨fun _ => ?_, fun h => absurd h (by simp)⟩
      rw [cx', cv']; exact f4
    · by_cases hqp : q = p
      · subst hqp
        simp only [doY, Function.update_of_ne hq2, Function.update_self, hfdef]
        refine ⟨fun _ => ?_, fun h => by rw [hlp] at h; exact absurd h (by simp)⟩
        rw [cu', cx']; exact f3
      · simp only [doY, Function.update_of_ne hq2, Function.update_of_ne hqp, hfdef]
        refine ⟨fun hl => ?_, fun hl => (cS q hq).2 hl⟩
        have h1 := (cS q hq).1 hl
        rcases hB q hq with h | h
        · rw [hl] at h; exact absurd h (by simp)
        · simp only [hcol', Function.update_apply, ite_eq_right h.1, ite_eq_right h.2]; exact h1

theorem inv_H {W S p p2 : ℕ} {s : PSt} (hW : W ≤ 40) (hok : okH W s p p2 = true)
    (hI : GInv W S s) : GInv W (stepH W p p2 S) (doH s p p2) := by
  simp only [okH, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨hp, hp2⟩, hne⟩, hlp⟩, hlp2⟩, hshare⟩ := hok
  intro w hw
  unfold stepH at hw
  obtain ⟨ab, hab, h⟩ := foldl_lor_zero _ w _ hw
  have hge := pairs_ge1 hab
  have hb : ab.1 - 1 < 3 ∧ ab.2 - 1 < 3 ∧ 1 ≤ ab.2 := by
    rcases pairs_cases hab with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨w0, hS, hlt0, hd0p, hd0p2, rfl⟩ := gmv_spec hW hp hp2 hne hb.1 hb.2.1 h
  obtain ⟨-, col, c4, cE, cS⟩ := hI w0 hS
  have h1 : col (s.bd p).1 ^^^ col (s.bd p).2 = ab.1 := by
    have := (cS p hp).1 hlp; rw [hd0p] at this; omega
  have h2 : col (s.bd p).2 ^^^ col (s.bd p2).2 = ab.2 := by
    have := (cS p2 hp2).1 hlp2; rw [hd0p2, ← hshare] at this; omega
  obtain ⟨g1, g2, -, -, hb3⟩ := h_facts hab _ _ _ (c4 _) (c4 _) (c4 _) h1 h2
  set f := Function.update (Function.update (fun r => digit w0 r) p ((ab.1 ^^^ ab.2) - 1)) p2 0
    with hfdef
  have hf : ∀ r, f r < 3 := upd_lt (upd_lt (fun r => digit_lt w0 r) hb3) (by norm_num)
  refine ⟨fromDigits_lt _ hf W, col, c4, ?_, ?_⟩
  · intro e he
    simp only [doH, List.mem_cons] at he
    rcases he with rfl | he
    · exact g1
    · exact cE e he
  · intro q hq
    rw [digit_upd hf hq]
    by_cases hq2 : q = p2
    · subst hq2
      simp only [doH, Function.update_self, hfdef]
      exact ⟨fun h => absurd h (by simp), fun _ => by simp⟩
    · by_cases hqp : q = p
      · subst hqp
        simp only [doH, Function.update_of_ne hq2, Function.update_self, hfdef]
        exact ⟨fun _ => g2, fun h => by rw [hlp] at h; exact absurd h (by simp)⟩
      · simp only [doH, Function.update_of_ne hq2, Function.update_of_ne hqp, hfdef]
        exact cS q hq

theorem x_facts {c : ℕ × ℕ × ℕ × ℕ} (hc : c ∈ corners) : ∀ cu cv cw : ℕ, cu < 4 → cv < 4 → cw < 4 → cu ^^^ cv = c.1 → cv ^^^ cw = c.2.1 →
    ∃ cx < 4, cu ≠ cx ∧ cx ≠ cw ∧ cv ≠ cx ∧ c.2.2.1 - 1 + 1 = cu ^^^ cx ∧ c.2.2.2 - 1 + 1 = cx ^^^ cw := by
  have H : ∀ c ∈ corners, ∀ cu cv cw : Fin 4, cu.val ^^^ cv.val = c.1 → cv.val ^^^ cw.val = c.2.1 →
      ∃ cx : Fin 4, cu.val ≠ cx.val ∧ cx.val ≠ cw.val ∧ cv.val ≠ cx.val ∧ c.2.2.1 - 1 + 1 = cu.val ^^^ cx.val ∧ c.2.2.2 - 1 + 1 = cx.val ^^^ cw.val := by
    decide +kernel
  intro cu cv cw hu hv hw h1 h2
  obtain ⟨cx, h⟩ := H c hc ⟨cu, hu⟩ ⟨cv, hv⟩ ⟨cw, hw⟩ h1 h2
  exact ⟨cx, cx.2, h⟩

theorem corners_lt : ∀ c ∈ corners, 1 ≤ c.1 ∧ c.1 - 1 < 3 ∧ 1 ≤ c.2.1 ∧ c.2.1 - 1 < 3 ∧ c.2.2.1 - 1 < 3 ∧ c.2.2.2 - 1 < 3 := by decide

theorem inv_X {W S p p2 x : ℕ} {s : PSt} (hW : W ≤ 40) (hok : okX W s p p2 x = true)
    (hI : GInv W S s) : GInv W (stepX W p p2 S) (doX s p p2 x) := by
  simp only [okX, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hp, hp2⟩, hne⟩, hlp⟩, hlp2⟩, hshare⟩, hE⟩, hB⟩ := hok
  have hB : ∀ q < W, s.lv q = true → (s.bd q).1 ≠ x ∧ (s.bd q).2 ≠ x := fun q hq hl => by
    rcases hB q hq with h | h
    · rw [hl] at h; exact absurd h (by simp)
    · exact h
  intro w hw
  unfold stepX at hw
  obtain ⟨c, hc, h⟩ := foldl_lor_zero _ w _ hw
  obtain ⟨a1, a2, b1, b2, l1, l2⟩ := corners_lt c hc
  obtain ⟨w0, hS, hlt0, hd0p, hd0p2, rfl⟩ := gmv_spec hW hp hp2 hne a2 b2 h
  obtain ⟨-, col, c4, cE, cS⟩ := hI w0 hS
  have h1 : col (s.bd p).1 ^^^ col (s.bd p).2 = c.1 := by
    have := (cS p hp).1 hlp; rw [hd0p] at this; omega
  have h2 : col (s.bd p).2 ^^^ col (s.bd p2).2 = c.2.1 := by
    have := (cS p2 hp2).1 hlp2; rw [hd0p2, ← hshare] at this; omega
  obtain ⟨cx, hx4, f1, f2, f3, f4, f5⟩ := x_facts hc _ _ _ (c4 _) (c4 _) (c4 _) h1 h2
  set f := Function.update (Function.update (fun r => digit w0 r) p (c.2.2.1 - 1)) p2 (c.2.2.2 - 1) with hfdef
  have hf : ∀ r, f r < 3 := upd_lt (upd_lt (fun r => digit_lt w0 r) l1) l2
  set col' := Function.update col x cx with hcol'
  have co : ∀ {y}, y ≠ x → col' y = col y := fun h => Function.update_of_ne h _ _
  have cx' : col' x = cx := Function.update_self _ _ _
  refine ⟨fromDigits_lt _ hf W, col', ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y = x
    · rw [hy, cx']; exact hx4
    · rw [co hy]; exact c4 y
  · intro e he
    simp only [doX, List.mem_cons] at he
    rcases he with rfl | rfl | rfl | he
    · rw [co (hB p hp hlp).1, cx']; exact f1
    · rw [co (hB p2 hp2 hlp2).2, cx']; exact f2
    · rw [co (hB p hp hlp).2, cx']; exact f3
    · rw [co (hE e he).1, co (hE e he).2]; exact cE e he
  · intro q hq
    rw [digit_upd hf hq]
    by_cases hq2 : q = p2
    · subst hq2
      simp only [doX, Function.update_self, hfdef]
      refine ⟨fun _ => ?_, fun h => by rw [hlp2] at h; exact absurd h (by simp)⟩
      rw [cx', co (hB q hq hlp2).2]; exact f5
    · by_cases hqp : q = p
      · subst hqp
        simp only [doX, Function.update_of_ne hq2, Function.update_self, hfdef]
        refine ⟨fun _ => ?_, fun h => by rw [hlp] at h; exact absurd h (by simp)⟩
        rw [cx', co (hB q hq hlp).1]; exact f4
      · simp only [doX, Function.update_of_ne hq2, Function.update_of_ne hqp, hfdef]
        refine ⟨fun hl => ?_, fun hl => (cS q hq).2 hl⟩
        rw [co (hB q hq hl).1, co (hB q hq hl).2]; exact (cS q hq).1 hl

theorem codes9_lt {ab : ℕ × ℕ} (h : ab ∈ codes9) : ab.1 < 3 ∧ ab.2 < 3 := by
  simp only [codes9, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem inv_S {W S p q : ℕ} {s : PSt} (hW : W ≤ 40) (hp : p < W) (hq : q < W) (hne : p ≠ q)
    (hI : GInv W S s) : GInv W (swapS W p q S) (doS s p q) := by
  intro w hw
  unfold swapS at hw
  obtain ⟨ab, hab, h⟩ := foldl_lor_zero _ w _ hw
  have hl := codes9_lt hab
  obtain ⟨w0, hS, hlt0, hd0p, hd0q, rfl⟩ := gmv_spec hW hp hq hne hl.1 hl.2 h
  obtain ⟨-, col, c4, cE, cS⟩ := hI w0 hS
  set f := Function.update (Function.update (fun r => digit w0 r) p ab.2) q ab.1 with hfdef
  have hf : ∀ r, f r < 3 := upd_lt (upd_lt (fun r => digit_lt w0 r) hl.2) hl.1
  refine ⟨fromDigits_lt _ hf W, col, c4, cE, ?_⟩
  intro r hr
  rw [digit_upd hf hr]
  by_cases hrq : r = q
  · subst hrq
    simp only [doS, Function.update_self, hfdef]
    rw [← hd0p]; exact cS p hp
  · by_cases hrp : r = p
    · subst hrp
      simp only [doS, Function.update_of_ne hrq, Function.update_self, hfdef]
      rw [← hd0q]; exact cS q hq
    · simp only [doS, Function.update_of_ne hrq, Function.update_of_ne hrp, hfdef]
      exact cS r hr

/-! ### Whole runs -/

theorem inv_psim {W : ℕ} (hW : W ≤ 40) : ∀ (ops : List (ℕ × ℕ × ℕ)) (xs : List ℕ) (s s' : PSt) (S : ℕ),
    GInv W S s → psim W ops xs s = some s' → GInv W (run W ops S) s'
  | [], _, s, s', S, hI, h => by
    simp only [psim, Option.some.injEq] at h; subst h; exact hI
  | (t, p, p2) :: L, xs, s, s', S, hI, h => by
    simp only [psim] at h
    cases t with
    | zero =>
      cases xs with
      | nil => simp at h
      | cons x xs' =>
        simp only at h
        split_ifs at h with hok
        exact inv_psim hW L xs' _ s' _ (inv_Y hW hok hI) h
    | succ t =>
      cases t with
      | zero =>
        simp only at h
        split_ifs at h with hok
        exact inv_psim hW L xs _ s' _ (inv_H hW hok hI) h
      | succ t =>
        cases xs with
        | nil => simp at h
        | cons x xs' =>
          simp only at h
          split_ifs at h with hok
          exact inv_psim hW L xs' _ s' _ (inv_X hW hok hI) h

theorem inv_pswaps {W : ℕ} (hW : W ≤ 40) : ∀ (sw : List (ℕ × ℕ)) (s s' : PSt) (S : ℕ),
    GInv W S s → pswaps W sw s = some s' → GInv W (swaps W sw S) s'
  | [], s, s', S, hI, h => by
    simp only [pswaps, Option.some.injEq] at h; subst h; exact hI
  | (p, q) :: L, s, s', S, hI, h => by
    simp only [pswaps] at h
    split_ifs at h with hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hok
    exact inv_pswaps hW L _ s' _ (inv_S hW hok.1.1 hok.1.2 hok.2 hI) h

theorem fromDigits_trunc (f : ℕ → ℕ) {m : ℕ} (h : ∀ r, m ≤ r → f r = 0) :
    ∀ W, m ≤ W → fromDigits f W = fromDigits f m
  | 0, hm => by rw [Nat.le_zero.mp hm]
  | W + 1, hm => by
    rcases Nat.eq_or_lt_of_le hm with e | e
    · rw [e]
    · simp only [fromDigits]; rw [h W (by omega), zero_mul, add_zero]
      exact fromDigits_trunc f h W (by omega)

theorem digit_big {W x r : ℕ} (hx : x < 3 ^ W) (hr : W ≤ r) : digit x r = 0 := by
  unfold digit
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hr))]

/-- The words of the projected final set. -/
theorem final_words {prs : List (ℕ × ℕ)} {W k S : ℕ} {s : PSt} (hW : W ≤ 40) (hk : 2 ≤ k)
    (hkW : k ≤ W) (hI : GInv W S s) (hf : finOK prs W k s = true) {w : ℕ}
    (hw : (proj W (k - 1) S).testBit w = true) :
    w < 3 ^ (k - 1) ∧ ∃ col : ℕ → ℕ, (∀ x, col x < 4) ∧
      (∀ pq ∈ prs, pq.1 < pq.2 ∧ col pq.1 ≠ col pq.2) ∧
      ∀ q < k - 1, digit w q + 1 = col q ^^^ col (q + 1) := by
  simp only [finOK, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hf
  obtain ⟨⟨hlv, hbd⟩, hpr⟩ := hf
  have hc : ∃ c < 3, (gmv1 W (k - 1) c 0 S).testBit w = true := by
    unfold proj at hw
    change (gmv1 W (k - 1) 0 0 S ||| (gmv1 W (k - 1) 1 0 S ||| gmv1 W (k - 1) 2 0 S)).testBit w = true at hw
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hw
    rcases hw with h | h | h
    · exact ⟨0, by norm_num, h⟩
    · exact ⟨1, by norm_num, h⟩
    · exact ⟨2, by norm_num, h⟩
  obtain ⟨c, hc3, h⟩ := hc
  obtain ⟨w0, hS, hlt0, -, rfl⟩ := gmv1_spec hW (show k - 1 < W by omega) hc3 h
  obtain ⟨-, col, c4, cE, cS⟩ := hI w0 hS
  set f := Function.update (fun r => digit w0 r) (k - 1) 0 with hfdef
  have hf3 : ∀ r, f r < 3 := upd_lt (fun r => digit_lt w0 r) (by norm_num)
  have hz : ∀ r, k - 1 ≤ r → f r = 0 := by
    intro r hr
    by_cases e : r = k - 1
    · subst e; simp [hfdef]
    · simp only [hfdef, Function.update_of_ne e]
      by_cases hrW : r < W
      · have hl := hlv r hrW
        have : s.lv r = false := by rw [hl]; simp; omega
        exact (cS r hrW).2 this
      · exact digit_big hlt0 (by omega)
  refine ⟨?_, col, c4, ?_, ?_⟩
  · rw [fromDigits_trunc f hz W (by omega)]; exact fromDigits_lt f hf3 _
  · intro pq hpq
    obtain ⟨h1, e, he, h2⟩ := hpr pq hpq
    refine ⟨h1, ?_⟩
    rcases h2 with rfl | rfl
    · exact cE _ he
    · exact Ne.symm (cE _ he)
  · intro q hq
    rw [digit_upd hf3 (by omega)]
    simp only [hfdef, Function.update_of_ne (show q ≠ k - 1 by omega)]
    have hl : s.lv q = true := by rw [hlv q (by omega)]; simp; omega
    have h1 := (cS q (by omega)).1 hl
    have hmod : (q + 1) % k = q + 1 := Nat.mod_eq_of_lt (by omega)
    rcases hbd q (by omega) with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, hmod] at h1; exact h1
    · rw [e1, e2, hmod, Nat.xor_comm] at h1; exact h1

theorem xstep : ∀ a b c d e : Fin 4, e.val ^^^ (a.val ^^^ c.val ^^^ d.val) = a.val ^^^ b.val →
    e.val = b.val ^^^ c.val ^^^ d.val := by decide

/-- **Good words are good.** Every ring vector whose word lies in the glued good set extends to
a coloring of the configuration. -/
theorem glue_good {C : FCT.Dred.Conf} {W k : ℕ} {ops : List (ℕ × ℕ × ℕ)} {xs : List ℕ}
    {sw : List (ℕ × ℕ)} (hplan : planOK C.pairs W k ops xs sw = true) (hkC : C.k = k)
    (hkF : C.k ≤ C.nF) {v : List ℕ} (hv : RingVec (k - 1) v)
    (hw : (good W k ops sw).testBit (dI v (k - 1)) = true) : C.Good v := by
  obtain ⟨hvl, hv4, hvp, hvp0⟩ := hv
  unfold planOK at hplan
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hplan
  obtain ⟨⟨⟨⟨h3, hW⟩, hk2⟩, hkW⟩, hrest⟩ := hplan
  match xs, hrest with
  | x0 :: x1 :: x2 :: xs', hrest =>
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hrest
    obtain ⟨⟨⟨h01, h02⟩, h12⟩, hrest⟩ := hrest
    split at hrest
    · rename_i s hs
      split at hrest
      · rename_i s' hs'
        have I0 := inv_init hW h3 h01 h02 h12
        have I1 := inv_psim hW ops xs' _ s _ I0 hs
        have I2 := inv_pswaps hW sw s s' _ I1 hs'
        obtain ⟨-, col, c4, cpr, cdig⟩ := final_words hW hk2 hkW I2 hrest hw
        set n := k - 1 with hn
        have g4 := get_lt4 hv4
        set col2 : ℕ → ℕ := fun x => col x ^^^ col 0 ^^^ Dred.get v 0 with hcol2
        have c24 : ∀ x, col2 x < 4 := fun x => xor_lt4 (xor_lt4 (c4 x) (c4 0)) (g4 0)
        have hrel : ∀ i, i < k → col2 i = Dred.get v i := by
          intro i
          induction i with
          | zero => intro _; simp [hcol2]
          | succ i ih =>
            intro hi
            have ih' := ih (by omega)
            have hd := cdig i (by omega)
            rw [digit_dI hv4 hvp (show i < n by omega)] at hd
            have h0 := hvp (i + 1) (by omega) (by omega)
            simp only [Nat.add_sub_cancel] at h0
            have e : Dred.get v (i + 1) ^^^ Dred.get v i = col i ^^^ col (i + 1) := by omega
            rw [← ih'] at e
            simp only [hcol2] at e ⊢
            exact (xstep ⟨col i, c4 i⟩ ⟨col (i + 1), c4 _⟩ ⟨col 0, c4 0⟩ ⟨Dred.get v 0, g4 0⟩
              ⟨Dred.get v (i + 1), g4 _⟩ e).symm
        refine ⟨(List.range C.nF).map col2, by simp, ?_, ?_, ?_⟩
        · intro d hd
          simp only [List.mem_map] at hd
          obtain ⟨x, -, rfl⟩ := hd
          exact c24 x
        · intro i hi
          rw [hvl] at hi
          rw [FCT.Dred.get_map_range _ (by omega)]
          exact hrel i (by omega)
        · intro pq hpq hlt
          simp only [List.length_map, List.length_range] at hlt
          obtain ⟨h1, hne⟩ := cpr pq hpq
          refine ⟨h1, ?_⟩
          rw [FCT.Dred.get_map_range _ (by omega), FCT.Dred.get_map_range _ hlt]
          intro e
          simp only [hcol2] at e
          exact hne (Nat.xor_left_inj.mp (Nat.xor_left_inj.mp e))
      · exact absurd hrest (by simp)
    · exact absurd hrest (by simp)
  | [], hrest => exact absurd hrest (by simp)
  | [_], hrest => exact absurd hrest (by simp)
  | [_, _], hrest => exact absurd hrest (by simp)

end FCT.Bulk

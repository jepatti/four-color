module

public import Traces.Basic

@[expose] public section

/-!
# Words and shapes, and turning a ring

A word that some trace fits spells a `Fam.Shape`, and the traces that fit the word are those that fill the shape (`fits_spell`,
`exists_shape`). So `Closed` is the same as `Fam.Stable`, which is what the base library proves about the colorings of a map
(`closed_iff`). A shape is easily turned round the ring by one edge; this gives the same for words
(`exists_turn`).
-/

namespace Traces

open Fam (Shape MS Brk PopOK)

/-- the word of a shape -/
def spell : Shape → Word
  | .nil => []
  | .skip w => spell w ++ [.skip]
  | .pair w v t => spell w ++ .opn :: spell v ++ [if t then .diff else .same]

theorem spell_append (v w : Shape) : spell (v ++ w) = spell v ++ spell w := by
  induction w with
  | nil => simp [spell]
  | skip w ih => simp [spell, ih]
  | pair w v d ih => simp [spell, ih]

theorem fits_of_ms {t : List Color} {w : Shape} (h : MS t w) : ∀ (S : List Bool) (r : List Color) (u : Word),
    fits S (t ++ r) (spell w ++ u) = fits S r u := by
  induction h with
  | nil => intros; rfl
  | skip _ ih => intro S r u; simp only [spell, List.append_assoc, ih]; rfl
  | @pair _ _ _ _ x y d _ _ hx hy hp ih ih' =>
    intro S r u
    simp only [spell, List.append_assoc, List.cons_append, ih]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hp with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;>
      first | exact absurd hp (by decide) | exact absurd rfl hp | simp [step, ih']

theorem ms_of_fits (w : Shape) : ∀ (S : List Bool) (t : List Color) (u : Word), fits S t (spell w ++ u) = true →
    ∃ a r, t = a ++ r ∧ MS a w ∧ fits S r u = true := by
  induction w with
  | nil => exact fun S t u h => ⟨[], t, rfl, .nil, h⟩
  | skip w ih =>
    intro S t u h
    simp only [spell, List.append_assoc] at h
    obtain ⟨a, r, rfl, ha, h⟩ := ih _ _ _ h
    obtain _ | ⟨e, r⟩ := r
    · simp at h
    · cases e <;> simp [step] at h
      exact ⟨a ++ [c1], r, by simp, .skip ha, h⟩
  | pair w v d ih ih' =>
    intro S t u h
    simp only [spell, List.append_assoc, List.cons_append] at h
    obtain ⟨a, r, rfl, ha, h⟩ := ih _ _ _ h
    obtain _ | ⟨x, r⟩ := r
    · simp at h
    have key : ∀ b, Brk x → (b = true ↔ x = c3) → fits (b :: S) r (spell v ++ ((if d then Sym.diff else .same) :: u)) = true →
        ∃ a' r', a ++ x :: r = a' ++ r' ∧ MS a' (.pair w v d) ∧ fits S r' u = true := by
      intro b hx hb h
      obtain ⟨m, r, rfl, hm, h⟩ := ih' _ _ _ h
      obtain _ | ⟨y, r⟩ := r
      · simp at h
      have : Brk y ∧ PopOK d x y ∧ fits S r u = true := by
        rcases hx with rfl | rfl <;> cases y <;> cases d <;> cases b <;> simp_all [step, Brk, PopOK]
      exact ⟨a ++ x :: m ++ [y], r, by simp, .pair ha hm hx this.1 this.2.1, this.2.2⟩
    cases x <;> simp [step] at h
    · exact key false (.inl rfl) (by decide) h
    · exact key true (.inr rfl) (by decide) h

/-- the traces that fit the word of a shape are those that fill the shape -/
theorem fits_spell {t : List Color} {w : Shape} : fits [] t (spell w) = true ↔ MS t w := by
  constructor
  · intro h
    rw [← List.append_nil (spell w)] at h
    obtain ⟨a, r, rfl, ha, h⟩ := ms_of_fits w _ _ _ h
    obtain _ | ⟨x, r⟩ := r
    · simpa using ha
    · simp at h
  · intro h
    have := fits_of_ms h [] [] []
    simp only [List.append_nil] at this
    rw [this]; rfl

/-- a word that some trace fits is the word of a shape, followed for each open bracket by its end and the word of a shape -/
theorem exists_spell : ∀ (u : Word) (S : List Bool) (t : List Color), fits S t u = true →
    ∃ w u', u = spell w ++ u' ∧ (S = [] ∧ u' = [] ∨ ∃ (b : Bool) (S' : List Bool) (d : Bool) (v : Word) (t' : List Color), S = b :: S' ∧ u' = (if d then Sym.diff else .same) :: v ∧ fits S' t' v = true)
  | [], S, t, h => by
    obtain _ | _ := t
    · obtain _ | _ := S
      · exact ⟨.nil, [], rfl, .inl ⟨rfl, rfl⟩⟩
      · simp at h
    · simp at h
  | s :: u, S, [], h => by simp at h
  | s :: u, S, e :: t, h => by
    rw [fits_cons] at h
    have pop : ∀ d : Bool, s = (if d then Sym.diff else .same) → ∃ w u', s :: u = spell w ++ u' ∧
        (S = [] ∧ u' = [] ∨ ∃ (b : Bool) (S' : List Bool) (d : Bool) (v : Word) (t' : List Color), S = b :: S' ∧ u' = (if d then Sym.diff else .same) :: v ∧ fits S' t' v = true) := by
      rintro d rfl
      obtain _ | ⟨b, S⟩ := S
      · cases e <;> cases d <;> simp [step] at h
      · refine ⟨.nil, _, rfl, .inr ⟨b, S, d, u, t, rfl, rfl, ?_⟩⟩
        cases e <;> cases d <;> cases b <;> simp_all [step]
    cases s with
    | same => exact pop false rfl
    | diff => exact pop true rfl
    | skip =>
      cases e <;> simp [step] at h
      obtain ⟨w, u', rfl, hu⟩ := exists_spell u S t h
      refine ⟨.skip .nil ++ w, u', ?_, hu⟩
      simp [spell_append, spell]
    | opn =>
      have : ∃ b, fits (b :: S) t u = true := by cases e <;> simp [step] at h <;> exact ⟨_, h⟩
      obtain ⟨b, h⟩ := this
      obtain ⟨w, u', hu, ⟨h', -⟩ | ⟨_, _, d, v, t', h1, rfl, h'⟩⟩ := exists_spell u _ t h
      · simp at h'
      obtain ⟨rfl, rfl⟩ := List.cons.inj h1
      have hl : v.length < u.length + 1 := by rw [hu]; simp; omega
      obtain ⟨w', u'', rfl, hu'⟩ := exists_spell v _ t' h'
      refine ⟨.pair .nil w d ++ w', u'', ?_, hu'⟩
      rw [spell_append, hu]; simp [spell]
termination_by u => u.length

theorem exists_shape {u : Word} {t : List Color} (h : fits [] t u = true) : ∃ w, spell w = u := by
  obtain ⟨w, u', rfl, ⟨-, rfl⟩ | ⟨_, _, _, _, _, h, _⟩⟩ := exists_spell u _ _ h
  · exact ⟨w, by simp⟩
  · simp at h

/-- `Closed` is the notion used for the maps of the base library. -/
theorem closed_iff {P : List Color → Prop} : Closed P ↔ Fam.Stable P := by
  refine forall₂_congr fun t _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨u, h1, h2⟩
    obtain ⟨w, rfl⟩ := exists_shape h1
    exact ⟨w, fits_spell.1 h1, fun t' h => h2 t' (fits_spell.2 h)⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨spell w, fits_spell.2 h1, fun t' h => h2 t' (fits_spell.1 h)⟩

theorem leads_iff {P : List Color → Prop} {t : List Color} : Leads P t ↔ Fam.Leads P t := by
  simp only [Leads, Fam.Leads, closed_iff]

/-- a trace leads to traces of its own length -/
theorem leads_length {P : List Color → Prop} {t : List Color} (h : Fam.Leads P t) : Fam.Leads (fun u => P u ∧ u.length = t.length) t := by
  rw [← leads_iff] at h ⊢
  intro Q hQ ht
  obtain ⟨u, h1, h2, h3⟩ := h (fun u => Q u ∧ u.length = t.length) (fun u ⟨hu, hl⟩ => by
    obtain ⟨h1, w, h2, h3⟩ := hQ u hu
    exact ⟨fun g => ⟨h1 g, by simpa using hl⟩, w, h2, fun v hv => ⟨h3 v hv, by rw [length_of_fits _ _ _ hv, ← length_of_fits _ _ _ h2, hl]⟩⟩) ⟨ht, rfl⟩
  exact ⟨u, ⟨h1, h3⟩, h2⟩

theorem notMem_zero {t : List Color} {u : Word} (h : fits [] t u = true) : (0 : Color) ∉ t := by
  obtain ⟨w, rfl⟩ := exists_shape h
  exact (fits_spell.1 h).zero_notMem

theorem ms_sum {t : List Color} {w : Shape} (h : MS t w) : ∀ {t' : List Color}, MS t' w → t.sum = t'.sum := by
  induction h with
  | nil => intro t' h; cases h; rfl
  | skip _ ih => intro t' h; cases h with | skip h => simp [ih h]
  | pair _ _ hx hy hp ih ih' =>
    intro t' h
    cases h with
    | pair h k hx' hy' hp' =>
      simp only [List.sum_append, List.sum_cons, List.sum_nil, ih h, ih' k]
      have : ∀ a b x y x' y' : Color, x + y = x' + y' → a + (x + b) + (y + 0) = a + (x' + b) + (y' + 0) := by decide
      apply this
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;>
        rcases hp with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ <;> rcases hp' with ⟨h, hp'⟩ | ⟨h, hp'⟩ <;>
        first | rfl | exact absurd h (by decide) | exact absurd hp (by decide) | exact absurd hp' (by decide)

/-- all traces of a word have the same sum -/
theorem sum_eq {t t' : List Color} {u : Word} (h : fits [] t u = true) (h' : fits [] t' u = true) : t.sum = t'.sum := by
  obtain ⟨w, rfl⟩ := exists_shape h
  exact ms_sum (fits_spell.1 h) (fits_spell.1 h')

/-! ### Turning the ring by one edge -/

/-- the shape after the last edge has moved to the front -/
def back : Shape → Shape
  | .nil => .nil
  | .skip w => .skip .nil ++ w
  | .pair w v t => .pair .nil w t ++ v

theorem ms_back {a : List Color} {w : Shape} {y : Color} (h : MS (a ++ [y]) w) : MS (y :: a) (back w) := by
  generalize ht : a ++ [y] = t at h
  cases h with
  | nil => simp at ht
  | skip h =>
    obtain ⟨rfl, e⟩ := List.append_inj' ht rfl
    obtain rfl : y = c1 := by simpa using e
    exact (MS.skip .nil).append h
  | pair h k hx hy hp =>
    obtain ⟨rfl, e⟩ := List.append_inj' ht rfl
    obtain rfl := (List.cons.inj e).1
    have := (MS.pair .nil h hy hx (hp.imp (And.imp_right Eq.symm) (And.imp_right Ne.symm))).append k
    simpa [back] using this

theorem ms_forth {a : List Color} {w : Shape} {y : Color} (h : MS (y :: a) (back w)) : MS (a ++ [y]) w := by
  cases w with
  | nil => generalize ht : y :: a = t at h; cases h; simp at ht
  | skip w =>
    obtain ⟨b, r, e, hb, h'⟩ := ms_of_fits (.skip .nil) [] (y :: a) (spell w) (by
      have := fits_spell.2 h
      rwa [back, spell_append] at this)
    generalize hw : Shape.skip .nil = q at hb
    cases hb with
    | nil => cases hw
    | pair => cases hw
    | skip hb =>
      cases hw; cases hb
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact .skip (fits_spell.1 h')
  | pair w v t =>
    obtain ⟨b, r, e, hb, h'⟩ := ms_of_fits (.pair .nil w t) [] (y :: a) (spell v) (by
      have := fits_spell.2 h
      rwa [back, spell_append] at this)
    cases hb with
    | pair hb k hx hy hp =>
      cases hb
      simp only [List.nil_append, List.cons_append, List.append_assoc, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have := MS.pair k (fits_spell.1 h') hy hx (hp.imp (And.imp_right Eq.symm) (And.imp_right Ne.symm))
      simpa using this

theorem fits_back {t : List Color} {w : Shape} (h : t.length = (spell w).length) :
    fits [] (t.rotate (t.length - 1)) (spell (back w)) = fits [] t (spell w) := by
  rcases List.eq_nil_or_concat t with rfl | ⟨a, y, rfl⟩
  · cases w <;> simp [spell] at h
    rfl
  rw [List.concat_eq_append]
  have : (a ++ [y]).rotate ((a ++ [y]).length - 1) = y :: a := by simp
  rw [this, Bool.eq_iff_iff, fits_spell, fits_spell]
  exact ⟨ms_forth, ms_back⟩

theorem fits_back_iter {n : ℕ} : ∀ (j : ℕ) (w : Shape) (t : List Color), t.length = n → (spell w).length = n →
    ∃ v, (spell v).length = n ∧ ∀ t : List Color, t.length = n → fits [] (t.rotate (j * (n - 1))) (spell v) = fits [] t (spell w)
  | 0, w, _, _, h => ⟨w, h, fun t _ => by simp⟩
  | j + 1, w, t, ht, h => by
    obtain ⟨v, hv, H⟩ := fits_back_iter j w t ht h
    refine ⟨back v, ?_, fun t ht => ?_⟩
    · rw [← hv]
      cases v <;> simp [back, spell, spell_append]
      omega
    · rw [← H t ht, Nat.succ_mul, ← List.rotate_rotate]
      have := fits_back (t := t.rotate (j * (n - 1))) (w := v) (by simp [ht, hv])
      rwa [List.length_rotate, ht] at this

/-- **A word can be turned round the ring.** -/
theorem exists_turn (i : ℕ) (u : Word) : ∃ v : Word, ∀ t : List Color, fits [] (t.rotate i) v = fits [] t u := by
  by_cases h : ∃ t, fits [] t u = true
  · obtain ⟨t, h⟩ := h
    obtain ⟨w, rfl⟩ := exists_shape h
    set n := (spell w).length with hn
    obtain ⟨v, hv, H⟩ := fits_back_iter (i * (n - 1)) w t (length_of_fits _ _ _ h) rfl
    refine ⟨spell v, fun t => ?_⟩
    by_cases ht : t.length = n
    · obtain rfl | hz := List.eq_nil_or_concat t
      · have := H [] ht
        simp only [List.rotate_nil] at this ⊢
        exact this
      have hz : n ≠ 0 := by obtain ⟨a, b, rfl⟩ := hz; simp at ht; omega
      rw [← H t ht, ← List.rotate_mod t i, ← List.rotate_mod t (i * (n - 1) * (n - 1)), ht]
      congr 2
      obtain _ | m := n
      · exact absurd rfl hz
      · rw [Nat.add_sub_cancel, Nat.mul_assoc, Nat.mul_mod, show m * m % (m + 1) = 1 % (m + 1) by
          obtain _ | k := m
          · rfl
          · rw [show (k + 1) * (k + 1) = 1 + (k + 1 + 1) * k by ring, Nat.add_mul_mod_self_left]]
        simp
    · have h1 : fits [] (t.rotate i) (spell v) = false := by
        by_contra e
        exact ht (by rw [hn, ← hv, ← length_of_fits _ _ _ (by simpa using e), List.length_rotate])
      have h2 : fits [] t (spell w) = false := by
        by_contra e
        exact ht (length_of_fits _ _ _ (by simpa using e))
      rw [h1, h2]
  · refine ⟨[.same], fun t => ?_⟩
    have h1 : fits [] t u = false := by simpa using fun e => h ⟨t, e⟩
    rw [h1]
    cases t.rotate i with
    | nil => rfl
    | cons x r => cases x <;> rfl

theorem rotate_back {α : Type*} (y : List α) (j : ℕ) : (y.rotate j).rotate (y.length - j % y.length) = y := by
  rcases Nat.eq_zero_or_pos y.length with h | h
  · simp [List.length_eq_zero_iff.1 h]
  · rw [List.rotate_rotate, ← List.rotate_mod, ← Nat.mod_add_mod, Nat.add_sub_cancel' (Nat.mod_lt j h).le]
    simp

theorem rotate_back' {α : Type*} (y : List α) (j : ℕ) : (y.rotate (y.length - j % y.length)).rotate j = y := by
  have := rotate_back y j
  rw [List.rotate_rotate] at this ⊢
  rwa [Nat.add_comm]

/-- the traces of `P`, read from edge `j` on -/
def rotSet (j : ℕ) (P : List Color → Prop) (t : List Color) : Prop := ∃ s, P s ∧ t = s.rotate j

theorem Closed.rotate {U : List Color → Prop} (hU : Closed U) (j : ℕ) : Closed (rotSet j U) := by
  rintro t ⟨s, hs, rfl⟩
  obtain ⟨hp, w, hm, hall⟩ := hU s hs
  obtain ⟨v, hv⟩ := exists_turn j w
  refine ⟨fun g => ⟨s.map g, hp g, List.map_rotate _ _ _⟩, v, (hv s).trans hm, fun t' ht => ?_⟩
  exact ⟨_, hall _ ((hv _).symm.trans (by rw [rotate_back']; exact ht)), (rotate_back' t' j).symm⟩

/-- `Leads` may be read from any edge of the ring -/
theorem leads_rotate {P : List Color → Prop} (j : ℕ) {t : List Color} (h : Leads P t) :
    Leads (rotSet j P) (t.rotate j) := by
  refine leads_transfer (Dom := fun l => l.length = t.length) (fun l => l.rotate j) (fun s _ hs => ⟨s, hs, rfl⟩)
    (fun g s => (List.map_rotate _ _ _).symm) (fun g s hs => by simpa using hs) (fun x hx w hm => ?_) rfl h
  obtain ⟨v, hv⟩ := exists_turn (t.length - j % t.length) w
  have key : ∀ y : List Color, y.length = t.length → fits [] y v = fits [] (y.rotate j) w := by
    intro y hy
    rw [← hv, ← hy, rotate_back]
  refine ⟨v, by rw [key x hx]; exact hm, fun y hy => ?_⟩
  have hl : y.length = t.length := by
    rw [length_of_fits _ _ _ hy, ← length_of_fits _ _ _ ((key x hx).trans hm), hx]
  exact ⟨hl, by rw [← key y hl]; exact hy⟩

end Traces

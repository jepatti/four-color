module

public import Bernhart.Step
public import Traces.Shapes
public import Traces.Table

@[expose] public section

/-!
# A Kempe table for one ring

For a few small wheels the Kempe argument is a finite table. A row holds a trace, already renamed so that the exchange leaves the edges with sum `1`
alone, and several *answers*: traces that extend, given with the colors of the neighbors, or renamed and turned traces of later rows. `cov` checks that
every way to exchange along the pairs of the row's trace leads to one of the answers. It follows all of them at once: they are stored by columns, bit `i`
of the two numbers of a column is the letter of answer `i` there. So a set of answers is a number.

`table_sound`: every trace of a table that passes leads to a trace that extends.
-/

namespace Bernhart
open List Traces Fam.Color
open Fam hiding Leads

/-- the letter of answer `i` in a column -/
def ltr (i : ℕ) (x : ℕ × ℕ) : Color := bif x.1.testBit i then (bif x.2.testBit i then c3 else c1) else bif x.2.testBit i then c2 else c0
/-- answer `i` -/
def ansC (cs : List (ℕ × ℕ)) (i : ℕ) : List Color := cs.map (ltr i)

/-- the number of letters that open or close a pair -/
def cnt : List Color → ℕ
  | [] => 0
  | c1 :: t => cnt t
  | _ :: t => cnt t + 1

/-- All words that fit the trace `t` with open pairs `S` also fit one of the answers in `al`. An open pair holds the letter of `t` there, and the
lower bits of the answers. `k` is the number of open pairs, `r` that of the letters left that open or close one. -/
def cov : List Color → List (ℕ × ℕ) → List (Bool × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _, al => !Nat.beq al 0
  | e :: t, x :: cs, S, k, r, al =>
    let u := Nat.land al x.2
    match e with
    | c0 => true
    | c1 => cov t cs S k r (Nat.xor (Nat.land al x.1) (Nat.land u x.1))
    | c2 => cond (Nat.blt k r) (cov t cs ((false, x.1) :: S) (k + 1) (r - 1) u) true &&
      match S with
      | [] => true
      | (b, m) :: S => cov t cs S (k - 1) (r - 1) (cond b (Nat.land u (Nat.xor x.1 m)) (Nat.xor u (Nat.land u (Nat.xor x.1 m))))
    | c3 => cond (Nat.blt k r) (cov t cs ((true, x.1) :: S) (k + 1) (r - 1) u) true &&
      match S with
      | [] => true
      | (b, m) :: S => cov t cs S (k - 1) (r - 1) (cond b (Nat.xor u (Nat.land u (Nat.xor x.1 m))) (Nat.land u (Nat.xor x.1 m)))
  | _ :: _, [], _, _, _, _ => false

theorem step_len {e : Color} {s : Sym} {S S' : List Bool} (h : step e s S = some S') : S.length + cnt [] ≤ S'.length + cnt [e] := by
  cases e <;> cases s <;> (try simp [step] at h; done) <;> rcases S with _ | ⟨_ | _, S⟩ <;> simp [step] at h <;> subst h <;> simp [cnt]
theorem cnt_cons (e : Color) (t : List Color) : cnt (e :: t) = cnt t + cnt [e] := by cases e <;> rfl
theorem depth_le : ∀ {t : List Color} {S : List Bool} {w : Word}, fits S t w = true → S.length ≤ cnt t
  | [], S, [], h => by
    rw [fits_nil_nil, List.isEmpty_iff] at h; rw [h]; exact Nat.le_refl 0
  | [], _, _ :: _, h => by simp at h
  | _ :: _, _, [], h => by simp at h
  | e :: t, S, s :: w, h => by
    rw [fits_cons] at h
    cases hs : step e s S with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some S' =>
      rw [hs] at h
      have h1 := depth_le (show fits S' t w = true from h)
      have h2 := step_len hs
      rw [cnt_cons]; simp only [cnt] at h2 ⊢; omega

theorem tb_and {a b i : ℕ} : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem tb_xor {a b i : ℕ} : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i

theorem cov_sound : ∀ {t : List Color} {cs : List (ℕ × ℕ)} {S : List (Bool × ℕ)} {k r al : ℕ} {w : Word}, cov t cs S k r al = true → k = S.length →
    r = cnt t → t.length = cs.length → fits (S.map Prod.fst) t w = true →
    ∃ i, al.testBit i = true ∧ fits (S.map fun s => s.2.testBit i) (ansC cs i) w = true
  | [], cs, S, k, r, al, w, h, _, _, hl, hw => by
    obtain rfl : cs = [] := by cases cs <;> simp_all
    obtain rfl : w = [] := by cases w <;> simp_all
    obtain rfl : S = [] := by simpa using hw
    have : al ≠ 0 := by rintro rfl; simp [cov] at h
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero this
    exact ⟨i, hi, rfl⟩
  | _ :: _, [], _, _, _, _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _, _ :: _, _, _, _, _, [], _, _, _, _, hw => by simp at hw
  | e :: t, x :: cs, S, k, r, al, s :: w, h, hk, hr, hl, hw => by
    have hd := depth_le hw
    rw [fits_cons] at hw
    have hl' : t.length = cs.length := by simpa using hl
    -- one more open pair
    have opn : ∀ (b : Bool), e = (cond b c3 c2) → s = .opn →
        (cond (Nat.blt k r) (cov t cs ((b, x.1) :: S) (k + 1) (r - 1) (Nat.land al x.2)) true) = true →
        ∃ i, al.testBit i = true ∧ fits (S.map fun s => s.2.testBit i) (ansC (x :: cs) i) (s :: w) = true := by
      rintro b rfl rfl h
      have hw : fits (b :: S.map Prod.fst) t w = true := by cases b <;> exact hw
      have hc : cnt ((cond b c3 c2) :: t) = cnt t + 1 := by cases b <;> rfl
      have hb : Nat.blt k r = true := by
        have := depth_le hw; simp only [length_cons, length_map] at this
        exact by rw [Nat.blt_eq]; omega
      rw [hb, Bool.cond_true] at h
      obtain ⟨i, h1, h2⟩ := cov_sound (S := (b, x.1) :: S) h (by simp [hk]) (by omega) hl' hw
      rw [tb_and, Bool.and_eq_true] at h1
      refine ⟨i, h1.1, ?_⟩
      simp only [ansC, map_cons, fits_cons, ltr, h1.2] at h2 ⊢
      cases hx : x.1.testBit i <;> rw [hx] at h2 <;> exact h2
    -- a pair closed
    have cls : ∀ (b b' : Bool) (m : ℕ) (S' : List (Bool × ℕ)), e = (cond b c3 c2) → S = (b', m) :: S' → s = (cond (b ^^ b') .diff .same) →
        cov t cs S' (k - 1) (r - 1) (cond (b ^^ b') (Nat.land (Nat.land al x.2) (Nat.xor x.1 m))
          (Nat.xor (Nat.land al x.2) (Nat.land (Nat.land al x.2) (Nat.xor x.1 m)))) = true → fits (S'.map Prod.fst) t w = true →
        ∃ i, al.testBit i = true ∧ fits (S.map fun s => s.2.testBit i) (ansC (x :: cs) i) (s :: w) = true := by
      rintro b b' m S' rfl rfl rfl h hw
      have hc : cnt ((cond b c3 c2) :: t) = cnt t + 1 := by cases b <;> rfl
      obtain ⟨i, h1, h2⟩ := cov_sound h (by simp [hk]) (by omega) hl' hw
      have h3 : al.testBit i = true ∧ x.2.testBit i = true ∧ (x.1.testBit i ^^ m.testBit i) = (b ^^ b') := by
        cases hb : (b ^^ b') <;> rw [hb] at h1 <;> simp only [Bool.cond_true, Bool.cond_false, tb_and, tb_xor] at h1 <;>
          cases h4 : al.testBit i <;> cases h5 : x.2.testBit i <;> cases h6 : (x.1.testBit i ^^ m.testBit i) <;> simp_all
      refine ⟨i, h3.1, ?_⟩
      simp only [ansC, map_cons, fits_cons, ltr, h3.2.1]
      have h4 := h3.2.2
      cases hx : x.1.testBit i <;> cases hm : m.testBit i <;> rw [hx, hm] at h4 <;> simp only [← h4] <;> exact h2
    cases e with
    | c0 => cases s <;> simp [step] at hw
    | c1 =>
      cases s <;> try (simp [step] at hw; done)
      obtain ⟨i, h1, h2⟩ := cov_sound (al := Nat.xor (Nat.land al x.1) (Nat.land (Nat.land al x.2) x.1)) h hk hr hl' hw
      simp only [tb_and, tb_xor] at h1
      have h3 : al.testBit i = true ∧ x.1.testBit i = true ∧ x.2.testBit i = false := by
        cases h4 : al.testBit i <;> cases h5 : x.2.testBit i <;> cases h6 : x.1.testBit i <;> simp_all
      refine ⟨i, h3.1, ?_⟩
      simp only [ansC, map_cons, fits_cons, ltr, h3.2.1, h3.2.2]
      exact h2
    | c2 =>
      have h := Bool.and_eq_true_iff.1 (show (_ && _) = true from h)
      cases s with
      | skip => simp [step] at hw
      | opn => exact opn false rfl rfl h.1
      | same =>
        rcases S with _ | ⟨⟨_ | _, m⟩, S⟩ <;> try (simp [step] at hw; done)
        exact cls false false m S rfl rfl rfl h.2 hw
      | diff =>
        rcases S with _ | ⟨⟨_ | _, m⟩, S⟩ <;> try (simp [step] at hw; done)
        exact cls false true m S rfl rfl rfl h.2 hw
    | c3 =>
      have h := Bool.and_eq_true_iff.1 (show (_ && _) = true from h)
      cases s with
      | skip => simp [step] at hw
      | opn => exact opn true rfl rfl h.1
      | same =>
        rcases S with _ | ⟨⟨_ | _, m⟩, S⟩ <;> try (simp [step] at hw; done)
        exact cls true true m S rfl rfl rfl h.2 hw
      | diff =>
        rcases S with _ | ⟨⟨_ | _, m⟩, S⟩ <;> try (simp [step] at hw; done)
        exact cls true false m S rfl rfl rfl h.2 hw

/-! ### Tables -/

/-- the color `c`, computed first -/
@[inline] def frc {α : Type} (c : Color) (f : Color → α) : α := match c with | c0 => f c0 | c1 => f c1 | c2 => f c2 | c3 => f c3
theorem frc_eq {α : Type} (c : Color) (f : Color → α) : frc c f = f c := by cases c <;> rfl
def eqc : Color → Color → Bool
  | c0, c0 | c1, c1 | c2, c2 | c3, c3 => true
  | _, _ => false
theorem eqc_iff : ∀ {a b : Color}, eqc a b = true ↔ a = b := by decide
theorem nec_iff : ∀ {a b : Color}, (!eqc a b) = true ↔ a ≠ b := by decide
def eql : List Color → List Color → Bool
  | [], [] => true
  | a :: s, b :: t => eqc a b && eql s t
  | _, _ => false
theorem eql_eq : ∀ {s t : List Color}, eql s t = true → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eql] at h
  | _ :: _, [], h => by simp [eql] at h
  | a :: s, b :: t, h => by
    simp only [eql, Bool.and_eq_true, eqc_iff] at h
    rw [h.1, eql_eq h.2]

/-- the trace of length `n` with the digits of `x` in base 4 -/
def dec : ℕ → ℕ → List Color
  | 0, _ => []
  | n + 1, x => of (x % 4) :: dec n (x / 4)

/-- an answer: a trace that extends, or row `j` after the turn `k` and the renaming `g` -/
inductive Ans
  | ext (w : ℕ)
  | row (j k : ℕ) (g : Ren)

section
variable (gd : ℕ → List Color → Bool) (act : ℕ → List Color → List Color) (n N : ℕ) (T : ℕ → ℕ)

/-- the answers `a, a + 1, …` of row `i` -/
def ansOK (i : ℕ) (cs : List (ℕ × ℕ)) : ℕ → List Ans → Bool
  | _, [] => true
  | a, .ext w :: l => gd w (ansC cs a) && ansOK i cs (a + 1) l
  | a, .row j k g :: l => Nat.blt i j && Nat.blt j N && eql (ansC cs a) ((act k (dec n (T j))).map g) && ansOK i cs (a + 1) l

/-- the check of row `i` with the columns `cs` and the answers `l` -/
def rowOK (i : ℕ) (cs : List (ℕ × ℕ)) (l : List Ans) : Bool :=
  Nat.beq cs.length n && cov (dec n (T i)) cs [] 0 (cnt (dec n (T i))) (2 ^ l.length - 1) && ansOK gd act n N T i cs 0 l

/-- the rows `i, i + 1, …` -/
def rowsOK : ℕ → List (List (ℕ × ℕ) × List Ans) → Bool
  | _, [] => true
  | i, r :: l => rowOK gd act n N T i r.1 r.2 && rowsOK (i + 1) l

variable {gd act n N T}
/-- row `i` passes -/
def Row (gd : ℕ → List Color → Bool) (act : ℕ → List Color → List Color) (n N : ℕ) (T : ℕ → ℕ) (i : ℕ) : Prop := ∃ cs l, rowOK gd act n N T i cs l = true

theorem rows_of : ∀ {i m : ℕ} {l : List (List (ℕ × ℕ) × List Ans)}, rowsOK gd act n N T i l = true → l.length = m →
    ∀ j, i ≤ j → j < i + m → Row gd act n N T j
  | i, m, [], _, hl, j, h1, h2 => by simp at hl; omega
  | i, m, r :: l, h, hl, j, h1, h2 => by
    simp only [rowsOK, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    · exact ⟨_, _, h.1⟩
    · exact rows_of h.2 rfl j h3 (by simp at hl; omega)
theorem rows_join {a b c : ℕ} (h1 : ∀ j, a ≤ j → j < b → Row gd act n N T j) (h2 : ∀ j, b ≤ j → j < c → Row gd act n N T j) :
    ∀ j, a ≤ j → j < c → Row gd act n N T j := fun j h3 h4 => by
  rcases Nat.lt_or_ge j b with h | h
  · exact h1 j h3 h
  · exact h2 j h h4

theorem leads_map {P : List Color → Prop} (g : Ren) {t : List Color} (h : Leads P t) : Leads P (t.map g) := fun Q hQ hq => by
  refine h Q hQ ?_
  have := (hQ _ hq).1 g⁻¹
  rwa [List.map_map, show (⇑g⁻¹ ∘ ⇑g : Color → Color) = id by funext c; simp, List.map_id] at this

variable {P : List Color → Prop} (hgd : ∀ w t, gd w t = true → P t) (hact : ∀ k t, Leads P t → Leads P (act k t))
include hgd hact

theorem ansOK_sound {i : ℕ} (ih : ∀ j, i < j → j < N → Leads P (dec n (T j))) {cs : List (ℕ × ℕ)} : ∀ {a : ℕ} {l : List Ans},
    ansOK gd act n N T i cs a l = true → ∀ b, a ≤ b → b < a + l.length → Leads P (ansC cs b)
  | a, [], _, b, h1, h2 => by simp at h2; omega
  | a, x :: l, h, b, h1, h2 => by
    have h4 : b < a + 1 + l.length := by simp at h2; omega
    cases x with
    | ext w =>
      simp only [ansOK, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h3
      · exact fun Q _ hq => ⟨_, hgd _ _ h.1, hq⟩
      · exact ansOK_sound ih h.2 b h3 h4
    | row j k g =>
      simp only [ansOK, Bool.and_eq_true, Nat.blt_eq] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | h3
      · rw [eql_eq h.1.2]; exact leads_map g (hact _ _ (ih j h.1.1.1 h.1.1.2))
      · exact ansOK_sound ih h.2 b h3 h4

/-- **Every trace of a table that passes leads to one that extends.** -/
theorem table_sound (h : ∀ i, 0 ≤ i → i < N → Row gd act n N T i) (i : ℕ) (hi : i < N) : Leads P (dec n (T i)) := by
  induction hm : N - i using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    obtain ⟨cs, l, h1⟩ := h i (Nat.zero_le _) hi
    simp only [rowOK, Bool.and_eq_true, Nat.beq_eq] at h1
    obtain ⟨⟨hl, hc⟩, ha⟩ := h1
    have dl : ∀ n x, (dec n x).length = n := fun n => by induction n with | zero => intro x; rfl | succ n ih => intro x; simp [dec, ih]
    intro Q hQ hq
    obtain ⟨-, w, hw, hall⟩ := hQ _ hq
    obtain ⟨b, hb, hf⟩ := cov_sound (S := []) hc rfl rfl (by rw [dl, hl]) hw
    have hb : b < l.length := by simpa [Nat.testBit_two_pow_sub_one] using hb
    exact ansOK_sound hgd hact (fun j h1 h2 => ih (N - j) (by omega) j h2 rfl) ha b (Nat.zero_le _) (by omega) Q hQ (hall _ hf)
end

/-! ### Traces that extend -/

/-- a run of the wheel automaton along a trace: `tg` are the tags of the ring places after the first, `w` the colors of the neighbors that come -/
def gdR (h f0 : Color) : Color → Color → Bool → List Bool → List Color → ℕ → Bool
  | k, f, _, [], [e], _ => eqc e k && !eqc k c0 && !eqc f c0 && !eqc f f0
  | k, f, np, true :: tg, e :: t, w => frc (k + e) fun c => !eqc e c0 && !eqc f c && !np && gdR h f0 c f true tg t w
  | k, f, _, false :: tg, e :: t, w => frc (k + e) fun c => frc (of (w % 4)) fun g =>
      !eqc e c0 && !eqc f c && !eqc g h && !eqc g f && !eqc g c && gdR h f0 c g false tg t (w / 4)
  | _, _, _, _, _, _ => false

theorem gdR_sound {h f0 : Color} : ∀ {tg : List Bool} {t : List Color} {k f : Color} {np : Bool} {w : ℕ}, gdR h f0 k f np tg t w = true →
    ∃ L : CL, tgs L = tg ∧ steps k (L.map Prod.fst ++ [c0]) = t ∧ Prp k L ∧ URun (some ⟨h, f0, c0, f, np⟩) L
  | [], [], _, _, _, _, H => by simp [gdR] at H
  | [], [e], k, f, np, w, H => by
    simp only [gdR, Bool.and_eq_true, eqc_iff, nec_iff] at H
    obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := H
    exact ⟨[], rfl, by simp [steps], h1, decide_eq_true ⟨h2, h3⟩⟩
  | [], _ :: _ :: _, _, _, _, _, H => by simp [gdR] at H
  | true :: _, [], _, _, _, _, H => by simp [gdR] at H
  | false :: _, [], _, _, _, _, H => by simp [gdR] at H
  | true :: tg, e :: t, k, f, np, w, H => by
    simp only [gdR, frc_eq, Bool.and_eq_true, nec_iff] at H
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, H⟩ := H
    obtain ⟨L, rfl, rfl, h6, h7⟩ := gdR_sound H
    refine ⟨(k + e, true) :: L, rfl, ?_, ⟨fun h => h1 ((by decide : ∀ k e : Color, k = k + e → e = c0) _ _ h), h6⟩, some ⟨h, f0, c0, f, true⟩,
      decide_eq_true ⟨h2, rfl, rfl, rfl, fun _ => ⟨by simpa using h3, rfl, rfl⟩, nofun⟩, h7⟩
    simp only [map_cons, cons_append, steps]
    rw [(by decide : ∀ k e : Color, k + (k + e) = e) k e]
  | false :: tg, e :: t, k, f, np, w, H => by
    simp only [gdR, frc_eq, Bool.and_eq_true, nec_iff] at H
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, H⟩ := H
    obtain ⟨L, rfl, rfl, h6, h7⟩ := gdR_sound H
    refine ⟨(k + e, false) :: L, rfl, ?_, ⟨fun h => h1 ((by decide : ∀ k e : Color, k = k + e → e = c0) _ _ h), h6⟩, some ⟨h, f0, c0, of (w % 4), false⟩,
      decide_eq_true ⟨h2, rfl, rfl, rfl, nofun, fun _ => ⟨rfl, h3, h4, h5⟩⟩, h7⟩
    simp only [map_cons, cons_append, steps]
    rw [(by decide : ∀ k e : Color, k + (k + e) = e) k e]

/-- the check of a trace that extends; the digits of `w` in base 4 are the colors of the hub and the neighbors. If `pin`, the hub has the color `0`. -/
def gdB (pin : Bool) (tg : List Bool) (w : ℕ) (t : List Color) : Bool :=
  frc (of (w % 4)) fun h => frc (of (w / 4 % 4)) fun f =>
    (!pin || eqc h c0) && !eqc f h && !eqc f c0 && gdR h f c0 f false tg t (w / 16)

/-- the trace `t` belongs to a coloring of the ring that extends -/
def ExtT (pin : Bool) (tg : List Bool) (t : List Color) : Prop :=
  ∃ L h f, tgs L = tg ∧ trace (c0 :: L.map Prod.fst) = t ∧ Prp c0 L ∧ (pin = true → h = c0) ∧ f ≠ h ∧ f ≠ c0 ∧ URun (some ⟨h, f, c0, f, false⟩) L

theorem gdB_sound {pin : Bool} {tg : List Bool} (w : ℕ) (t : List Color) (h : gdB pin tg w t = true) : ExtT pin tg t := by
  simp only [gdB, frc_eq, Bool.and_eq_true, nec_iff] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨L, a1, a2, a3, a4⟩ := gdR_sound h4
  exact ⟨L, _, _, a1, a2, a3, fun hp => by rw [hp] at h1; exact eqc_iff.1 h1, h2, h3, a4⟩

/-! ### The traces to start from -/

/-- the trace `t` extends, by one of the lists `ws`, or a renaming of it is a row -/
def lookB (gd : ℕ → List Color → Bool) (n N : ℕ) (T : ℕ → ℕ) (ws : List ℕ) (t : List Color) : Bool :=
  ws.any (gd · t) || (List.range N).any fun j => allPerms.any fun g => eql t ((dec n (T j)).map g)

theorem lookB_sound {gd : ℕ → List Color → Bool} {n N : ℕ} {T : ℕ → ℕ} {ws : List ℕ} {t : List Color} {P : List Color → Prop}
    (hgd : ∀ w t, gd w t = true → P t) (hT : ∀ i < N, Leads P (dec n (T i))) (h : lookB gd n N T ws t = true) : Leads P t := by
  simp only [lookB, Bool.or_eq_true, List.any_eq_true, mem_range] at h
  rcases h with ⟨w, -, h⟩ | ⟨j, hj, g, -, h⟩
  · exact fun Q _ hq => ⟨_, hgd _ _ h, hq⟩
  · rw [eql_eq h]; exact leads_map g (hT j hj)

end Bernhart

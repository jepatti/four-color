import FourColor.Chromogram

/-!
# Regions of a chromogram, and region flips (fan lemma, obligation O1)

A trace `et` matching a chromogram `w` (skip color `c1`) splits the ring faces into *regions*:
faces `p ≤ q` (positions `0 .. et.length`, position `et.length` standing for face `0`) are in
the same region when the bracket word between them is balanced, i.e. the height `ht w` is the same
at both ends and never lower in between (`SameReg`).  Flipping any union of regions (adding `c1`
to the colors of its faces, i.e. toggling `c2 ↔ c3` on the edges where the union is entered or
left) gives a trace that still matches `w` (`matchg_flip`).  This is the chromogram form of
"swapping a Kempe chain"; no Jordan curve argument is needed.
-/

namespace FourColor
namespace Fan

open Color

/-- The height contribution of a chromogram symbol. -/
def sym : GramSymbol → ℤ
  | .push => 1
  | .skip => 0
  | .pop0 => -1
  | .pop1 => -1

/-- The height of the bracket word `w` after its first `i` symbols. -/
def ht (w : Chromogram) (i : ℕ) : ℤ := ((w.take i).map sym).sum

/-- `p ≤ q` are in the same region of `w`. -/
def SR (w : Chromogram) (p q : ℕ) : Prop :=
  ht w p = ht w q ∧ ∀ t, p ≤ t → t ≤ q → ht w p ≤ ht w t

/-- Toggle a color by `c1` when `p` holds. -/
def tg (p : Bool) (e : Color) : Color := if p then e + c1 else e

/-- Toggle the colors of a list at the positions where `t` holds, starting at index `i`. -/
def tog (t : ℕ → Bool) : ℕ → List Color → List Color
  | _, [] => []
  | i, e :: et => tg (t i) e :: tog t (i + 1) et

/-- `CompatF ps t w i`: the toggles `t` (from index `i`) agree at both ends of every chord of `w`,
with `ps` the toggles of the chords still open. -/
def CompatF : List Bool → (ℕ → Bool) → Chromogram → ℕ → Prop
  | ps, _, [], _ => ps = []
  | ps, t, .push :: w, i => CompatF (t i :: ps) t w (i + 1)
  | ps, t, .skip :: w, i => t i = false ∧ CompatF ps t w (i + 1)
  | [], _, .pop0 :: _, _ => False
  | p :: ps, t, .pop0 :: w, i => t i = p ∧ CompatF ps t w (i + 1)
  | [], _, .pop1 :: _, _ => False
  | p :: ps, t, .pop1 :: w, i => t i = p ∧ CompatF ps t w (i + 1)

/-- xor of two stacks of bits (the second no longer than the first). -/
def xorL : List Bool → List Bool → List Bool
  | b :: lb, p :: ps => (b ^^ p) :: xorL lb ps
  | lb, _ => lb

theorem step_skip {e : Color} {lb lb' : List Bool} :
    matchStep e .skip lb = some lb' ↔ e = c1 ∧ lb' = lb := by
  cases e <;> simp [matchStep, eq_comm] <;> exact Iff.rfl

theorem step_push {e : Color} {lb lb' : List Bool} :
    matchStep e .push lb = some lb' ↔ (e = c2 ∨ e = c3) ∧ lb' = (e == c3) :: lb := by
  cases e <;> simp [matchStep, eq_comm] <;> exact Iff.rfl

theorem step_pop0 {e : Color} {lb lb' : List Bool} :
    matchStep e .pop0 lb = some lb' ↔ (e = c2 ∨ e = c3) ∧ lb = (e == c3) :: lb' := by
  cases e <;> rcases lb with _ | ⟨b, lb⟩ <;> (try cases b) <;>
    simp [matchStep]

theorem step_pop1 {e : Color} {lb lb' : List Bool} :
    matchStep e .pop1 lb = some lb' ↔ (e = c2 ∨ e = c3) ∧ lb = (e == c2) :: lb' := by
  cases e <;> rcases lb with _ | ⟨b, lb⟩ <;> (try cases b) <;>
    simp [matchStep]

theorem tg_hi {p : Bool} {e : Color} (he : e = c2 ∨ e = c3) :
    (tg p e = c2 ∨ tg p e = c3) ∧ (tg p e == c3) = ((e == c3) ^^ p) ∧
      (tg p e == c2) = ((e == c2) ^^ p) := by
  rcases he with rfl | rfl <;> cases p <;> decide

/-- **Lemma A.** Toggling a matching trace along compatible toggles keeps it matching. -/
theorem matchg_tog : ∀ (et : List Color) (w : Chromogram) (lb ps : List Bool) (t : ℕ → Bool)
    (i : ℕ), matchg lb et w = true → CompatF ps t w i → ps.length ≤ lb.length →
    matchg (xorL lb ps) (tog t i et) w = true
  | [], [], lb, ps, t, i, h, hc, hl => by
      simp only [CompatF] at hc; subst hc; cases lb <;> simp_all [xorL, tog]
  | [], _ :: _, _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, _, h, _, _ => by simp at h
  | e :: et, s :: w, lb, ps, t, i, h, hc, hl => by
      simp only [matchg_cons] at h
      cases hms : matchStep e s lb with
      | none => simp [hms] at h
      | some lb' =>
        simp only [hms, Option.elim] at h
        cases s with
        | skip =>
          simp only [CompatF] at hc
          obtain ⟨ht0, hc⟩ := hc
          obtain ⟨rfl, rfl⟩ := step_skip.1 hms
          simp only [tog, ht0, matchg_cons, tg, Bool.false_eq_true, ite_false, Option.elim]
          exact matchg_tog et w lb' ps t (i + 1) h hc hl
        | push =>
          simp only [CompatF] at hc
          obtain ⟨he, rfl⟩ := step_push.1 hms
          obtain ⟨he', h3, -⟩ := tg_hi (p := t i) he
          have hst : matchStep (tg (t i) e) .push (xorL lb ps) =
              some (((e == c3) ^^ t i) :: xorL lb ps) := by
            rw [step_push]; exact ⟨he', by rw [h3]⟩
          simp only [tog, matchg_cons, hst, Option.elim]
          have := matchg_tog et w _ (t i :: ps) t (i + 1) h hc (by simp; omega)
          simpa [xorL] using this
        | pop0 =>
          obtain ⟨he, rfl⟩ := step_pop0.1 hms
          cases ps with
          | nil => simp [CompatF] at hc
          | cons p ps =>
            simp only [CompatF] at hc
            obtain ⟨rfl, hc⟩ := hc
            obtain ⟨he', h3, -⟩ := tg_hi (p := t i) he
            have hst : matchStep (tg (t i) e) .pop0 (((e == c3) ^^ t i) :: xorL lb' ps) =
                some (xorL lb' ps) := by
              rw [step_pop0]; exact ⟨he', by rw [h3]⟩
            simp only [xorL, tog, matchg_cons]
            rw [hst]
            simp only [Option.elim]
            exact matchg_tog et w lb' ps t (i + 1) h hc (by simp at hl; omega)
        | pop1 =>
          obtain ⟨he, rfl⟩ := step_pop1.1 hms
          cases ps with
          | nil => simp [CompatF] at hc
          | cons p ps =>
            simp only [CompatF] at hc
            obtain ⟨rfl, hc⟩ := hc
            obtain ⟨he', -, h2⟩ := tg_hi (p := t i) he
            have hst : matchStep (tg (t i) e) .pop1 (((e == c2) ^^ t i) :: xorL lb' ps) =
                some (xorL lb' ps) := by
              rw [step_pop1]; exact ⟨he', by rw [h2]⟩
            simp only [xorL, tog, matchg_cons]
            rw [hst]
            simp only [Option.elim]
            exact matchg_tog et w lb' ps t (i + 1) h hc (by simp at hl; omega)

theorem ht_succ {w : Chromogram} {i : ℕ} {s : GramSymbol} {rest : Chromogram}
    (h : w.drop i = s :: rest) : ht w (i + 1) = ht w i + sym s := by
  have hi : w[i]? = some s := by rw [← List.head?_drop, h]; rfl
  simp [ht, List.take_add_one, hi]

theorem ht_le_length {w : Chromogram} {i : ℕ} (h : w.length ≤ i) : ht w i = ht w w.length := by
  simp [ht, List.take_of_length_le h]

/-- The invariant of Lemma B at position `i` with open-chord toggles `ps`: `G ℓ` is the last
position at height `ht w i - ℓ`. -/
def InvB (w : Chromogram) (δ : ℕ → Bool) (i : ℕ) (ps : List Bool) (G : ℕ → ℕ) : Prop :=
  G 0 = i ∧ ht w i = ps.length ∧
  (∀ ℓ ≤ ps.length, ht w (G ℓ) = ht w i - ℓ ∧ G ℓ ≤ i ∧
    ∀ t, G ℓ ≤ t → t ≤ i → ht w i - ℓ ≤ ht w t) ∧
  ∀ ℓ (h : ℓ < ps.length), ps[ℓ] = (δ (G ℓ) != δ (G (ℓ + 1)))

theorem compatF_of_inv (w : Chromogram) (δ : ℕ → Bool)
    (hnn : ∀ t ≤ w.length, 0 ≤ ht w t) (hend : ht w w.length = 0)
    (hδ : ∀ p q, p ≤ q → q ≤ w.length → SR w p q → δ p = δ q) :
    ∀ n i ps G, w.length - i = n → i ≤ w.length → InvB w δ i ps G →
      CompatF ps (fun j => δ j != δ (j + 1)) (w.drop i) i := by
  intro n
  induction n with
  | zero =>
    intro i ps G hn hi ⟨hG0, hlen, _, _⟩
    have hi' : i = w.length := by omega
    subst hi'
    rw [List.drop_length]
    simp only [CompatF]
    rw [hend] at hlen
    exact List.length_eq_zero_iff.1 (by omega)
  | succ n ih =>
    intro i ps G hn hi ⟨hG0, hlen, hG, hps⟩
    have hil : i < w.length := by omega
    obtain ⟨s, rest, hdrop⟩ : ∃ s rest, w.drop i = s :: rest :=
      List.exists_cons_of_ne_nil (by simp; omega)
    have hrest : w.drop (i + 1) = rest := by
      rw [← List.drop_drop, hdrop]; rfl
    have hsucc := ht_succ hdrop
    have hnext := hnn (i + 1) (by omega)
    rw [hdrop]
    have hG0' := hG 0 (Nat.zero_le _)
    -- the step for symbols that keep or raise the height
    cases s with
    | skip =>
      simp only [sym, add_zero] at hsucc
      have hsr : δ i = δ (i + 1) :=
        hδ i (i + 1) (by omega) (by omega) ⟨hsucc.symm, fun t h1 h2 => by
          rcases (show t = i ∨ t = i + 1 by omega) with rfl | rfl <;> simp [hsucc]⟩
      simp only [CompatF]
      refine ⟨by simp [hsr], ?_⟩
      rw [← hrest]
      refine ih (i + 1) ps (fun ℓ => if ℓ = 0 then i + 1 else G ℓ) (by omega) (by omega)
        ⟨by simp, by rw [hsucc, hlen], fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
      · rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
        · refine ⟨by simp, by simp, fun t h1 h2 => ?_⟩
          simp at h1; rw [show t = i + 1 by omega]; simp
        · obtain ⟨h1, h2, h3⟩ := hG ℓ hℓ
          simp only [show ℓ ≠ 0 by omega, ite_false]
          refine ⟨by rw [h1, hsucc], by omega, fun t ht1 ht2 => ?_⟩
          rcases (show t ≤ i ∨ t = i + 1 by omega) with h | rfl
          · rw [hsucc]; exact h3 t ht1 h
          · rw [hsucc]; omega
      · have := hps ℓ hℓ
        rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
        · simp only [ite_true, show (0 + 1 ≠ 0) from by omega, ite_false]
          rw [this, hG0, hsr]
        · simp only [show ℓ ≠ 0 by omega, show ℓ + 1 ≠ 0 by omega, ite_false]; exact this
    | push =>
      simp only [sym] at hsucc
      simp only [CompatF]
      rw [← hrest]
      refine ih (i + 1) _ (fun ℓ => if ℓ = 0 then i + 1 else G (ℓ - 1)) (by omega) (by omega)
        ⟨by simp, by simp [hsucc, hlen], fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
      · rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
        · refine ⟨by simp, by simp, fun t h1 h2 => ?_⟩
          simp at h1; rw [show t = i + 1 by omega]; simp
        · simp only [List.length_cons] at hℓ
          obtain ⟨h1, h2, h3⟩ := hG (ℓ - 1) (by omega)
          simp only [show ℓ ≠ 0 by omega, ite_false]
          refine ⟨by rw [h1, hsucc]; push_cast [show ℓ - 1 + 1 = ℓ by omega]; omega,
            by omega, fun t ht1 ht2 => ?_⟩
          rcases (show t ≤ i ∨ t = i + 1 by omega) with h | rfl
          · have := h3 t ht1 h; rw [hsucc]; push_cast [show ℓ - 1 + 1 = ℓ by omega] at this ⊢
            omega
          · rw [hsucc]; push_cast [show ℓ - 1 + 1 = ℓ by omega]; omega
      · rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
        · simp only [ite_true, List.getElem_cons_zero, zero_add, show (1 ≠ 0) from by omega,
            ite_false, Nat.sub_self, hG0]
          cases δ i <;> cases δ (i + 1) <;> rfl
        · obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
          simp only [List.length_cons] at hℓ
          have := hps ℓ' (by omega)
          simp only [List.getElem_cons_succ, show ℓ' + 1 ≠ 0 by omega, show ℓ' + 1 + 1 ≠ 0 by omega,
            ite_false, Nat.add_sub_cancel]
          exact this
    | pop0 | pop1 =>
      simp only [sym] at hsucc
      have hpos : 1 ≤ ps.length := by have := hnn (i + 1) (by omega); omega
      obtain ⟨p, ps0, rfl⟩ : ∃ p ps0, ps = p :: ps0 :=
        List.exists_cons_of_ne_nil (by intro h; simp [h] at hpos)
      obtain ⟨g1, g2, g3⟩ := hG 1 hpos
      have hsr : δ (G 1) = δ (i + 1) :=
        hδ (G 1) (i + 1) (by omega) (by omega) ⟨by rw [g1, hsucc]; push_cast; omega, fun t h1 h2 => by
          rcases (show t ≤ i ∨ t = i + 1 by omega) with h | rfl
          · rw [g1]; exact g3 t h1 h
          · rw [g1, hsucc]; push_cast; omega⟩
      have hp := hps 0 (by simp)
      simp only [List.getElem_cons_zero, zero_add] at hp
      simp only [CompatF]
      refine ⟨by rw [hp, hG0, hsr], ?_⟩
      rw [← hrest]
      simp only [List.length_cons] at hlen hG hps
      refine ih (i + 1) ps0 (fun ℓ => if ℓ = 0 then i + 1 else G (ℓ + 1)) (by omega) (by omega)
        ⟨by simp, by rw [hsucc, hlen]; push_cast; omega, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
      · rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
        · refine ⟨by simp, by simp, fun t h1 h2 => ?_⟩
          simp at h1; rw [show t = i + 1 by omega]; simp
        · obtain ⟨h1, h2, h3⟩ := hG (ℓ + 1) (by omega)
          simp only [show ℓ ≠ 0 by omega, ite_false]
          refine ⟨by rw [h1, hsucc]; push_cast; omega, by omega, fun t ht1 ht2 => ?_⟩
          rcases (show t ≤ i ∨ t = i + 1 by omega) with h | rfl
          · have := h3 t ht1 h; rw [hsucc]; push_cast at this ⊢; omega
          · rw [hsucc]; push_cast; omega
      · have := hps (ℓ + 1) (by simp; omega)
        simp only [List.getElem_cons_succ] at this
        rcases Nat.eq_zero_or_pos ℓ with rfl | hpos
        · simp only [ite_true, show (0 + 1 ≠ 0) from by omega, ite_false]
          rw [this, ← hsr]
        · simp only [show ℓ ≠ 0 by omega, show ℓ + 1 ≠ 0 by omega, ite_false]; exact this


/-! ### Facts about a matching trace -/

theorem matchg_length : ∀ (lb : List Bool) (et : List Color) (w : Chromogram),
    matchg lb et w = true → w.length = et.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | lb, e :: et, s :: w, h => by
    simp only [matchg_cons] at h
    cases hms : matchStep e s lb with
    | none => simp [hms] at h
    | some lb' => simp only [hms, Option.elim] at h; simp [matchg_length lb' et w h]

theorem matchStep_len {e : Color} {s : GramSymbol} {lb lb' : List Bool}
    (h : matchStep e s lb = some lb') : (lb'.length : ℤ) = lb.length + sym s := by
  cases s
  · obtain ⟨_, rfl⟩ := step_push.1 h; simp [sym]
  · obtain ⟨_, rfl⟩ := step_skip.1 h; simp [sym]
  · obtain ⟨_, rfl⟩ := step_pop0.1 h; simp [sym]
  · obtain ⟨_, rfl⟩ := step_pop1.1 h; simp [sym]

/-- Heights along a matching trace: never below `-lb.length`, ending at `-lb.length`. -/
theorem matchg_ht : ∀ (lb : List Bool) (et : List Color) (w : Chromogram),
    matchg lb et w = true →
      (∀ t ≤ w.length, 0 ≤ ht w t + lb.length) ∧ ht w w.length + lb.length = 0
  | lb, [], [], h => by
    simp only [matchg_nil_nil, List.isEmpty_iff] at h; subst h; simp [ht]
  | _, [], _ :: _, h => by simp at h
  | _, _ :: _, [], h => by simp at h
  | lb, e :: et, s :: w, h => by
    simp only [matchg_cons] at h
    cases hms : matchStep e s lb with
    | none => simp [hms] at h
    | some lb' =>
      simp only [hms, Option.elim] at h
      obtain ⟨ih1, ih2⟩ := matchg_ht lb' et w h
      have hl := matchStep_len hms
      have hsh : ∀ t, ht (s :: w) (t + 1) = sym s + ht w t := by
        intro t; simp [ht]
      refine ⟨fun t ht' => ?_, ?_⟩
      · rcases t with _ | t
        · simp [ht]
        · rw [hsh]; have := ih1 t (by simp at ht'; omega); omega
      · simp only [List.length_cons]; rw [hsh]; omega

/-- In a matching trace the skips are exactly the `c1` edges, and no edge is `0`. -/
theorem matchg_get : ∀ (lb : List Bool) (et : List Color) (w : Chromogram),
    matchg lb et w = true → ∀ i < et.length,
      et.getD i 0 ≠ 0 ∧ (w.getD i .skip = .skip ↔ et.getD i 0 = c1)
  | _, [], _, _, i, hi => by simp at hi
  | _, _ :: _, [], h, _, _ => by simp at h
  | lb, e :: et, s :: w, h, i, hi => by
    simp only [matchg_cons] at h
    cases hms : matchStep e s lb with
    | none => simp [hms] at h
    | some lb' =>
      simp only [hms, Option.elim] at h
      rcases i with _ | i
      · simp only [List.getD_cons_zero]
        cases s
        · obtain ⟨he, _⟩ := step_push.1 hms
          rcases he with rfl | rfl <;> simp
        · obtain ⟨rfl, _⟩ := step_skip.1 hms; simp
        · obtain ⟨he, _⟩ := step_pop0.1 hms
          rcases he with rfl | rfl <;> simp
        · obtain ⟨he, _⟩ := step_pop1.1 hms
          rcases he with rfl | rfl <;> simp
      · simp only [List.getD_cons_succ]
        exact matchg_get lb' et w h i (by simpa using hi)

/-- **O1, region flips.** Flipping any union of regions of `w` (a `δ` constant on regions)
keeps the trace matching `w`. -/
theorem matchg_flip {et : List Color} {w : Chromogram} (h : matchg [] et w = true)
    (δ : ℕ → Bool) (hδ : ∀ p q, p ≤ q → q ≤ w.length → SR w p q → δ p = δ q) :
    matchg [] (tog (fun j => δ j != δ (j + 1)) 0 et) w = true := by
  obtain ⟨hnn, hend⟩ := matchg_ht [] et w h
  replace hnn : ∀ t ≤ w.length, 0 ≤ ht w t := fun t ht' => by simpa using hnn t ht'
  replace hend : ht w w.length = 0 := by simpa using hend
  have hc := compatF_of_inv w δ hnn hend hδ (w.length - 0) 0 [] (fun _ => 0) rfl
    (Nat.zero_le _) ⟨rfl, by simp [ht], fun ℓ hℓ => ?_, fun ℓ hℓ => by simp at hℓ⟩
  · simpa [xorL] using matchg_tog et w [] [] _ 0 h (by simpa using hc) le_rfl
  · simp at hℓ; subst hℓ
    refine ⟨by simp, le_rfl, fun t h1 h2 => ?_⟩
    rw [show t = 0 by omega]; simp

end Fan
end FourColor


import FourColorGeometry.ValencyLowering

/-!
# Kempe co-closure is invariant under reading traces backwards

`gramRev w` is the chromogram `w` read backwards: each chord end becomes a chord
start, and each chord start becomes a chord end whose parity is that of its partner.
`matchg [] et w` iff `matchg [] et.reverse (gramRev w)`, in the two directions needed;
`coclosure_reverse` follows from `coclosure_transfer`.  This is what lets valency
lowering use a parent whose lowering is the *mirror image* of the child.
-/

namespace FourColor
namespace ValencyLowering

open Color

/-- One step of the reversing pass over the reversed chromogram, with the stack of
pending chord parities. -/
def revStep : GramSymbol → List Bool → GramSymbol × List Bool
  | .skip, st => (.skip, st)
  | .pop0, st => (.push, false :: st)
  | .pop1, st => (.push, true :: st)
  | .push, b :: st => (if b then .pop1 else .pop0, st)
  | .push, [] => (.pop0, [])

def revOut : Chromogram → List Bool → Chromogram
  | [], _ => []
  | s :: v, st => (revStep s st).1 :: revOut v (revStep s st).2

def revSt : Chromogram → List Bool → List Bool
  | [], st => st
  | s :: v, st => revSt v (revStep s st).2

/-- The chromogram read backwards. -/
def gramRev (w : Chromogram) : Chromogram := revOut w.reverse []

/-- `matchg` with the final stack returned. -/
def mrun : List Bool → List Color → Chromogram → Option (List Bool)
  | lb, [], [] => some lb
  | lb, e :: et, s :: w => (matchStep e s lb).bind fun lb' => mrun lb' et w
  | _, _, _ => none

def xorL : List Bool → List Bool → List Bool := List.zipWith Bool.xor

theorem matchg_eq_mrun : ∀ (lb : List Bool) (et : List Color) (w : Chromogram),
    matchg lb et w = (mrun lb et w).elim false List.isEmpty
  | lb, [], [] => rfl
  | lb, [], _ :: _ => rfl
  | lb, _ :: _, [] => rfl
  | lb, e :: et, s :: w => by
    simp only [matchg_cons, mrun]
    cases matchStep e s lb with
    | none => rfl
    | some lb' => exact matchg_eq_mrun lb' et w

theorem revOut_append : ∀ (u v : Chromogram) (st : List Bool),
    revOut (u ++ v) st = revOut u st ++ revOut v (revSt u st)
  | [], v, st => rfl
  | s :: u, v, st => by simp [revOut, revSt, revOut_append u v]

theorem revSt_append : ∀ (u v : Chromogram) (st : List Bool),
    revSt (u ++ v) st = revSt v (revSt u st)
  | [], v, st => rfl
  | s :: u, v, st => by simp [revSt, revSt_append u v]

theorem length_revOut : ∀ (u : Chromogram) (st : List Bool), (revOut u st).length = u.length
  | [], _ => rfl
  | s :: u, st => by simp [revOut, length_revOut u]

theorem mrun_append : ∀ (lb : List Bool) (a b : List Color) (u v : Chromogram),
    a.length = u.length →
      mrun lb (a ++ b) (u ++ v) = (mrun lb a u).bind fun l => mrun l b v
  | lb, [], b, [], v, _ => rfl
  | lb, [], b, _ :: _, v, h => by simp at h
  | lb, _ :: _, b, [], v, h => by simp at h
  | lb, e :: a, b, s :: u, v, h => by
    simp only [List.cons_append, mrun]
    cases matchStep e s lb with
    | none => rfl
    | some lb' => exact mrun_append lb' a b u v (by simpa using h)

theorem mrun_length : ∀ (lb : List Bool) (et : List Color) (w : Chromogram) (R : List Bool),
    mrun lb et w = some R → et.length = w.length
  | lb, [], [], _, _ => rfl
  | lb, [], _ :: _, _, h => by simp [mrun] at h
  | lb, _ :: _, [], _, h => by simp [mrun] at h
  | lb, e :: et, s :: w, R, h => by
    simp only [mrun] at h
    cases hm : matchStep e s lb with
    | none => rw [hm] at h; simp at h
    | some lb' =>
      rw [hm] at h
      simpa using mrun_length lb' et w R h

/-- Lengths of the two stacks agree along a reversed run. -/
theorem mrun_revOut_length : ∀ (v : Chromogram) (st R0 : List Bool) (x : List Color)
    (R : List Bool), R0.length = st.length → mrun R0 x (revOut v st) = some R →
      R.length = (revSt v st).length
  | [], st, R0, [], R, h0, h => by simp [revOut, mrun] at h; subst h; simpa [revSt] using h0
  | [], st, R0, _ :: _, R, _, h => by simp [revOut, mrun] at h
  | _ :: _, st, R0, [], R, _, h => by simp [revOut, mrun] at h
  | s :: v, st, R0, e :: x, R, h0, h => by
    simp only [revOut, mrun] at h
    cases hm : matchStep e (revStep s st).1 R0 with
    | none => rw [hm] at h; simp at h
    | some R1 =>
      rw [hm] at h
      apply mrun_revOut_length v _ R1 x R _ h
      revert hm
      cases s <;> rcases st with _ | ⟨b, st⟩ <;> rcases R0 with _ | ⟨r, R0⟩ <;> cases e <;>
        simp [revStep, matchStep] at h0 ⊢ <;> (try cases b) <;> (try cases r) <;>
        (try simp) <;> (try intro h; subst h) <;> simp_all

/-- The finite heart of the induction: one forward step against one backward step. -/
theorem step_iff (e : Color) (s : GramSymbol) (lb R' ST' : List Bool)
    (hR : R'.length = ST'.length) :
    (∃ lb', matchStep e s lb = some lb' ∧ ST'.length = lb'.length ∧ R' = xorL lb' ST') ↔
      ((revStep s ST').2.length = lb.length ∧
        mrun R' [e] [(revStep s ST').1] = some (xorL lb (revStep s ST').2)) := by
  cases s <;> cases e <;> rcases lb with _ | ⟨a, lb⟩ <;> rcases ST' with _ | ⟨b, ST'⟩ <;>
    rcases R' with _ | ⟨r, R'⟩ <;>
    simp [matchStep, revStep, mrun, xorL] <;>
    (try cases a) <;> (try cases b) <;> (try cases r) <;> simp at hR ⊢ <;>
    first | omega | simp_all [eq_comm (a := 0), List.length_eq_zero_iff] | skip

/-- **The reversal lemma.** -/
theorem matchg_rev_iff : ∀ (et : List Color) (w : Chromogram) (lb : List Bool),
    matchg lb et w = true ↔
      ((revSt w.reverse []).length = lb.length ∧
        mrun [] et.reverse (revOut w.reverse []) = some (xorL lb (revSt w.reverse [])))
  | [], [], lb => by
    cases lb <;> simp [revSt, revOut, mrun, xorL]
  | [], s :: w, lb => by
    simp only [matchg_nil_cons, Bool.false_eq_true, false_iff, not_and]
    intro _ h
    have := mrun_length _ _ _ _ h
    simp [length_revOut] at this
  | e :: et, [], lb => by
    simp only [matchg_cons_nil, Bool.false_eq_true, false_iff, not_and]
    intro _ h
    have := mrun_length _ _ _ _ h
    simp [revOut] at this
  | e :: et, s :: w, lb => by
    by_cases hl : et.length = w.length
    · simp only [matchg_cons, List.reverse_cons]
      rw [revOut_append, revSt_append, mrun_append _ _ _ _ _ (by simp [length_revOut, hl])]
      set ST' := revSt w.reverse []
      simp only [revOut, revSt]
      cases hO : mrun [] et.reverse (revOut w.reverse []) with
      | none =>
        simp only [Option.bind_none, reduceCtorEq, and_false, iff_false]
        cases hm : matchStep e s lb with
        | none => simp
        | some lb' =>
          simp only [Option.elim]
          intro h
          have := (matchg_rev_iff et w lb').mp h
          rw [hO] at this; simp at this
      | some R' =>
        simp only [Option.bind_some]
        rw [← step_iff e s lb R' ST' (mrun_revOut_length _ _ _ _ _ rfl hO)]
        constructor
        · intro h
          cases hm : matchStep e s lb with
          | none => rw [hm] at h; simp at h
          | some lb' =>
            rw [hm] at h
            have := (matchg_rev_iff et w lb').mp h
            rw [hO] at this
            exact ⟨lb', rfl, this.1, (Option.some.inj this.2)⟩
        · rintro ⟨lb', hm, h1, h2⟩
          rw [hm]
          exact (matchg_rev_iff et w lb').mpr ⟨h1, by rw [hO, h2]⟩
    · have h1 : matchg lb (e :: et) (s :: w) = false := by
        cases h : matchg lb (e :: et) (s :: w)
        · rfl
        · have := matchg_length _ _ _ h; simp at this; omega
      rw [h1]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro _ h
      have := mrun_length _ _ _ _ h
      simp [length_revOut] at this; omega

theorem matchg_gramRev {et : List Color} {w : Chromogram} (h : matchg [] et w = true) :
    matchg [] et.reverse (gramRev w) = true := by
  obtain ⟨h1, h2⟩ := (matchg_rev_iff et w []).mp h
  rw [List.length_nil, List.length_eq_zero_iff] at h1
  rw [matchg_eq_mrun, gramRev, h2, h1]; rfl

theorem matchg_of_gramRev {et : List Color} {w : Chromogram}
    (h : matchg [] et (gramRev w) = true) : matchg [] et.reverse w = true := by
  rw [matchg_eq_mrun] at h
  cases hO : mrun [] et (gramRev w) with
  | none => rw [hO] at h; simp at h
  | some R =>
    rw [hO] at h
    simp only [Option.elim, List.isEmpty_iff] at h
    subst h
    have hl := mrun_revOut_length w.reverse [] [] et [] rfl hO
    apply (matchg_rev_iff et.reverse w []).mpr
    refine ⟨by simpa using hl.symm, ?_⟩
    rw [List.reverse_reverse]
    have : revSt w.reverse [] = [] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    rw [this]; exact hO

/-- **Kempe co-closure is invariant under reversal.** -/
theorem coclosure_reverse {P : List Color → Prop} {κ : List Color}
    (h : KempeCoclosure P κ) : KempeCoclosure (fun t => P t.reverse) κ.reverse :=
  coclosure_transfer (Dom := fun _ => True) List.reverse (by simp)
    (fun g κ => (List.map_reverse ..).symm) (fun _ _ _ => trivial)
    (fun κ _ w' hw' => ⟨gramRev w', by simpa using matchg_gramRev hw',
      fun κ'' h'' => ⟨trivial, matchg_of_gramRev h''⟩⟩) trivial h

/-- D-reducibility read backwards. -/
theorem dreducible_reverse {P : List Color → Prop} {n : ℕ}
    (hK : ∀ κ, AllTr n κ → KempeCoclosure (fun t => P t.reverse) κ) :
    ∀ κ, AllTr n κ → KempeCoclosure P κ := by
  intro κ ⟨hlen, h0, hsum⟩
  have := coclosure_reverse (hK κ.reverse ⟨by simp [hlen], by simpa using h0,
    by simp [List.sum_reverse, hsum]⟩)
  simpa using this

/-- Negative control: reading backwards without converting the symbols fails. -/
example : matchg [] [c2, c2, c1] [.push, .pop0, .skip] = true ∧
    matchg [] [c1, c2, c2] [.skip, .pop0, .push] = false ∧
    matchg [] [c1, c2, c2] (gramRev [.push, .pop0, .skip]) = true := by decide

end ValencyLowering
end FourColor

import FourColor.Chromogram
import Mathlib.Tactic

/-!
# Balanced structure of chromogram matching

`matchg [] et w` (the port's stack machine) is equivalent to an inductive, stack-free description `MS et w`:
a matching is a sequence of atoms, each atom a skip (color `c1`) or a bracket pair (colors `c2`/`c3`)
around a matching. Left-recursive, so that proofs can follow "closed stretch, then one more atom".
-/

namespace FourColor.Sym

open FourColor Color

/-- bracket colors -/
def Brk (x : Color) : Prop := x = c2 ∨ x = c3

/-- a pop symbol `t` closes a push of color `x` with color `y` -/
def PopOK (t : GramSymbol) (x y : Color) : Prop :=
  (t = .pop0 ∧ x = y) ∨ (t = .pop1 ∧ x ≠ y)

/-- Stack-free matching of a trace against a chromogram. -/
inductive MS : List Color → Chromogram → Prop
  | nil : MS [] []
  | skip {et w} : MS et w → MS (et ++ [c1]) (w ++ [.skip])
  | pair {et w et1 w1 x y t} : MS et w → MS et1 w1 → Brk x → Brk y → PopOK t x y →
      MS (et ++ x :: et1 ++ [y]) (w ++ .push :: w1 ++ [t])

theorem MS.append {et w et2 w2} (h1 : MS et w) (h2 : MS et2 w2) : MS (et ++ et2) (w ++ w2) := by
  induction h2 with
  | nil => simpa using h1
  | skip _ ih => simpa [List.append_assoc] using MS.skip ih
  | pair _ h1' hx hy hp ih _ =>
    have := MS.pair ih h1' hx hy hp
    simpa [List.append_assoc] using this

/-- the stack bit of a bracket color -/
def bit (x : Color) : Bool := decide (x = c3)

theorem matchStep_push {x : Color} (hx : Brk x) (lb : List Bool) :
    matchStep x .push lb = some (bit x :: lb) := by
  rcases hx with rfl | rfl <;> rfl

theorem matchStep_pop {x y : Color} {t : GramSymbol} (hx : Brk x) (hy : Brk y) (hp : PopOK t x y)
    (lb : List Bool) : matchStep y t (bit x :: lb) = some lb := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hp with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    first | rfl | (exact absurd rfl h) | (exact absurd h (by decide))

/-- `MS` implies stack matching, in any context. -/
theorem MS.matchg_append {et w} (h : MS et w) : ∀ (lb : List Bool) (et2 : List Color) (w2 : Chromogram),
    matchg lb et2 w2 → matchg lb (et ++ et2) (w ++ w2) := by
  induction h with
  | nil => intro lb et2 w2 h; simpa using h
  | skip _ ih =>
    intro lb et2 w2 h
    have : matchg lb (c1 :: et2) (.skip :: w2) := by simpa [matchStep] using h
    simpa [List.append_assoc] using ih lb _ _ this
  | @pair et w et1 w1 x y t _ _ hx hy hp ih ih1 =>
    intro lb et2 w2 h
    have h3 : matchg (bit x :: lb) (y :: et2) (t :: w2) := by
      simp [matchStep_pop hx hy hp, h]
    have h2 := ih1 (bit x :: lb) _ _ h3
    have h1 : matchg lb (x :: (et1 ++ y :: et2)) (.push :: (w1 ++ t :: w2)) := by
      simp [matchStep_push hx, h2]
    simpa [List.append_assoc] using ih lb _ _ h1

theorem MS.matchg {et w} (h : MS et w) : matchg [] et w := by
  simpa using h.matchg_append [] [] [] (by simp)

/-- a frame of the stack machine: the matched stretch before an open push, and the push color -/
structure Frame where
  et : List Color
  w : Chromogram
  x : Color

def Frame.Good (f : Frame) : Prop := MS f.et f.w ∧ Brk f.x

/-- assemble open frames (top first) below the current stretch -/
def asmT : List Frame → List Color → List Color
  | [], cur => cur
  | f :: fs, cur => asmT fs (f.et ++ f.x :: cur)

def asmW : List Frame → Chromogram → Chromogram
  | [], cur => cur
  | f :: fs, cur => asmW fs (f.w ++ .push :: cur)

theorem asmT_append (fs : List Frame) (a b : List Color) : asmT fs (a ++ b) = asmT fs a ++ b := by
  induction fs generalizing a with
  | nil => rfl
  | cons f fs ih => simp only [asmT]; rw [← ih]; simp [List.append_assoc]

theorem asmW_append (fs : List Frame) (a b : Chromogram) : asmW fs (a ++ b) = asmW fs a ++ b := by
  induction fs generalizing a with
  | nil => rfl
  | cons f fs ih => simp only [asmW]; rw [← ih]; simp [List.append_assoc]

theorem brk_of_push {x : Color} {lb lb' : List Bool} (h : matchStep x .push lb = some lb') :
    Brk x ∧ lb' = bit x :: lb := by
  cases x <;> simp_all [matchStep, Brk, bit]

/-- Stack matching implies `MS`, generalised over the open frames. -/
theorem ms_of_matchg : ∀ (et : List Color) (w : Chromogram) (fs : List Frame) (ce : List Color) (cw : Chromogram),
    (∀ f ∈ fs, f.Good) → MS ce cw → matchg (fs.map fun f => bit f.x) et w →
    MS (asmT fs ce ++ et) (asmW fs cw ++ w) := by
  intro et
  induction et with
  | nil =>
    intro w fs ce cw hfs hc h
    cases w with
    | nil =>
      cases fs with
      | nil => simpa [asmT, asmW] using hc
      | cons f fs => simp [matchg] at h
    | cons s w => simp at h
  | cons e et ih =>
    intro w fs ce cw hfs hc h
    cases w with
    | nil => simp at h
    | cons s w =>
      rw [matchg_cons] at h
      cases hstep : matchStep e s (fs.map fun f => bit f.x) with
      | none => simp [hstep] at h
      | some lb' =>
        simp only [hstep, Option.elim] at h
        cases s with
        | skip =>
          have he : e = c1 ∧ lb' = fs.map fun f => bit f.x := by
            cases e <;> simp_all [matchStep]
          obtain ⟨rfl, rfl⟩ := he
          have := ih w fs (ce ++ [c1]) (cw ++ [.skip]) hfs (MS.skip hc) h
          simpa [asmT_append, asmW_append, List.append_assoc] using this
        | push =>
          obtain ⟨hx, rfl⟩ := brk_of_push hstep
          have := ih w (⟨ce, cw, e⟩ :: fs) [] [] (by
            intro f hf
            rcases List.mem_cons.1 hf with rfl | hf
            · exact ⟨hc, hx⟩
            · exact hfs f hf) MS.nil (by simpa using h)
          have e1 : asmT (⟨ce, cw, e⟩ :: fs) [] = asmT fs ce ++ [e] := by
            simp only [asmT]; rw [← asmT_append]
          have e2 : asmW (⟨ce, cw, e⟩ :: fs) [] = asmW fs cw ++ [.push] := by
            simp only [asmW]; rw [← asmW_append]
          simpa [e1, e2, List.append_assoc] using this
        | pop0 =>
          cases fs with
          | nil => cases e <;> simp [matchStep] at hstep
          | cons f fs =>
            have hf := hfs f (List.mem_cons_self ..)
            have hy : Brk e ∧ PopOK .pop0 f.x e ∧ lb' = fs.map fun f => bit f.x := by
              rcases hf.2 with hfx | hfx <;> cases e <;>
                simp_all [matchStep, Brk, PopOK, bit]
            obtain ⟨hy, hp, rfl⟩ := hy
            have hnew : MS (f.et ++ f.x :: ce ++ [e]) (f.w ++ .push :: cw ++ [.pop0]) :=
              MS.pair hf.1 hc hf.2 hy hp
            have := ih w fs _ _ (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) hnew h
            have e1 : asmT (f :: fs) ce ++ e :: et = asmT fs (f.et ++ f.x :: ce ++ [e]) ++ et := by
              simp only [asmT]; rw [← asmT_append, ← asmT_append]; simp [List.append_assoc]
            have e2 : asmW (f :: fs) cw ++ .pop0 :: w = asmW fs (f.w ++ .push :: cw ++ [.pop0]) ++ w := by
              simp only [asmW]; rw [← asmW_append, ← asmW_append]; simp [List.append_assoc]
            rw [e1, e2]; exact this
        | pop1 =>
          cases fs with
          | nil => cases e <;> simp [matchStep] at hstep
          | cons f fs =>
            have hf := hfs f (List.mem_cons_self ..)
            have hy : Brk e ∧ PopOK .pop1 f.x e ∧ lb' = fs.map fun f => bit f.x := by
              rcases hf.2 with hfx | hfx <;> cases e <;>
                simp_all [matchStep, Brk, PopOK, bit]
            obtain ⟨hy, hp, rfl⟩ := hy
            have hnew : MS (f.et ++ f.x :: ce ++ [e]) (f.w ++ .push :: cw ++ [.pop1]) :=
              MS.pair hf.1 hc hf.2 hy hp
            have := ih w fs _ _ (fun g hg => hfs g (List.mem_cons_of_mem _ hg)) hnew h
            have e1 : asmT (f :: fs) ce ++ e :: et = asmT fs (f.et ++ f.x :: ce ++ [e]) ++ et := by
              simp only [asmT]; rw [← asmT_append, ← asmT_append]; simp [List.append_assoc]
            have e2 : asmW (f :: fs) cw ++ .pop1 :: w = asmW fs (f.w ++ .push :: cw ++ [.pop1]) ++ w := by
              simp only [asmW]; rw [← asmW_append, ← asmW_append]; simp [List.append_assoc]
            rw [e1, e2]; exact this

/-- **Stack matching = balanced structure.** -/
theorem matchg_iff_MS (et : List Color) (w : Chromogram) : matchg [] et w ↔ MS et w :=
  ⟨fun h => by simpa [asmT, asmW] using ms_of_matchg et w [] [] [] (by simp) MS.nil (by simpa using h),
   MS.matchg⟩

end FourColor.Sym

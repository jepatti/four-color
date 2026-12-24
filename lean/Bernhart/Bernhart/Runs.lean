module

public import Bernhart.Words

@[expose] public section

/-!
# The ring colorings of the contractions are words of the automata

`twoGap_word` and `oneSix_word`: a coloring of the ring with the color `0` at all feet, up to a renaming of the other colors.
-/

namespace Bernhart
open List Fam Fam.Color Fam.Sym Wheels

theorem fit_rn (g : Ren) {P : List (Bool × Bool)} {L : CL} (h : Fit P L) : Fit P (rn g L) := by
  unfold Fit rn at *
  rw [forall₂_map_right_iff]
  exact h.imp fun p d h => ⟨h.1, fun e => by show g d.1 = c0; rw [h.2 e, Ren.apply_c0]⟩

/-- the places of a row of blocks -/
def feet (A : List Bool) : List (Bool × Bool) := A.flatMap fun b => [(false, true), (b, false)]

theorem fit_cons {p : Bool × Bool} {P : List (Bool × Bool)} {L : CL} (h : Fit (p :: P) L) :
    ∃ c M, L = (c, p.1) :: M ∧ (p.2 = true → c = c0) ∧ Fit P M := by
  obtain ⟨⟨c, t⟩, M, h1, h2, rfl⟩ := forall₂_cons_left_iff.1 h
  obtain ⟨rfl, h3⟩ := h1
  exact ⟨c, M, rfl, h3, h2⟩

/-- the letter before a foot, and the last one, is not `0` -/
theorem ne_of_foot {P : List (Bool × Bool)} {L : CL} {x : Color} (h : Fit P L) (hx : Prp x L) (hP : P = [] ∨ ∃ b Q, P = (b, true) :: Q) : x ≠ c0 := by
  rcases hP with rfl | ⟨b, Q, rfl⟩
  · cases h; exact hx
  · obtain ⟨c, M, rfl, h1, -⟩ := fit_cons h
    rw [← h1 rfl]; exact hx.1

theorem feet_head (A : List Bool) {P : List (Bool × Bool)} (hP : P = [] ∨ ∃ b Q, P = (b, true) :: Q) :
    feet A ++ P = [] ∨ ∃ b Q, feet A ++ P = (b, true) :: Q := by
  cases A with
  | nil => exact hP
  | cons a A => exact Or.inr ⟨_, _, rfl⟩

/-- two different colors are `1`, `2` after a renaming -/
theorem exists_ren : ∀ a b : Color, a ≠ c0 → b ≠ c0 → a ≠ b → ∃ g : Ren, g a = c1 ∧ g b = c2 := by decide
theorem exists_ren' : ∀ a : Color, a ≠ c0 → ∀ b, b ≠ c0 → ∃ g : Ren, g a = c1 ∧ (g b = c1 ∨ g b = c2) := by decide

/-- the mark after a stretch -/
def mark (tg h : Bool) (A : List Bool) : Bool := A.foldl (fun h t => t || (h && !tg)) h

theorem step_foot (tg p h s : Bool) : (twoGapK tg).step (key 3 p h s) c0 false = [key 4 p h s] := by
  revert tg p h s; decide
theorem step_letter : ∀ (tg p h s : Bool) (c : Color) (t : Bool), c ≠ c0 →
    key 3 (p ^^ t) (t || (h && !tg)) s ∈ (twoGapK tg).step (key 4 p h s) c t := by decide
theorem step_gap : ∀ (tg p : Bool) (a b : Color), a ≠ c0 → b ≠ c0 → a ≠ b →
    ∃ k ∈ (twoGapK tg).step (key 4 p true false) a false, key 3 (p ^^ tg) false true ∈ (twoGapK tg).step k b tg := by decide

theorem run_stretch (tg s : Bool) {P : List (Bool × Bool)} : ∀ (A : List Bool) {L : CL} {x : Color} (p h : Bool), Fit (feet A ++ P) L → Prp x L →
    (P = [] ∨ ∃ b Q, P = (b, true) :: Q) →
    ∃ M y, Fit P M ∧ Prp y M ∧ ((twoGapK tg).Run (key 3 (side p A) (mark tg h A) s) M → (twoGapK tg).Run (key 3 p h s) L)
  | [], L, x, p, h, hL, hx, _ => ⟨L, x, hL, hx, id⟩
  | t :: A, L, x, p, h, hL, hx, hP => by
    obtain ⟨c, M, rfl, h1, h2⟩ := fit_cons hL
    obtain ⟨d, M, rfl, -, h3⟩ := fit_cons h2
    obtain rfl := h1 rfl
    have hd : d ≠ c0 := Ne.symm hx.2.1
    obtain ⟨N, y, i1, i2, i3⟩ := run_stretch tg s A (p ^^ t) (t || (h && !tg)) h3 hx.2.2 hP
    exact ⟨N, y, i1, i2, fun hr => ⟨_, by rw [step_foot]; exact mem_singleton_self _, _, step_letter tg p h s d t hd, i3 hr⟩⟩

theorem twoGap_word (tg : Bool) {A C : List Bool} (hA : mark tg false A = true) (hC : mark tg false C = true)
    (hp : side (side false A ^^ tg) C = false) {L : CL}
    (h : Fit ([(false, true), (false, false), (false, false)] ++ (feet A ++ ([(false, true), (false, false), (tg, false)] ++ feet C))) ((c0, false) :: L))
    (hx : Prp c0 L) : ∃ g : Ren, (twoGapK tg).Lang (rn g L) := by
  obtain ⟨_, _, e, -, h⟩ := fit_cons h
  obtain ⟨-, rfl⟩ := cons.inj e
  obtain ⟨a, M, rfl, -, h⟩ := fit_cons h
  obtain ⟨b, M, rfl, -, h⟩ := fit_cons h
  have hb : b ≠ c0 := ne_of_foot h hx.2.2 (feet_head A (Or.inr ⟨_, _, rfl⟩))
  obtain ⟨g, ga, gb⟩ := exists_ren a b (Ne.symm hx.1) hb hx.2.1
  refine ⟨g, ?_⟩
  have h := fit_rn g h
  have hx := prp_map g (Ren.apply_c0 g) _ _ hx.2.2
  obtain ⟨M1, y, i1, i2, i3⟩ := run_stretch tg false A false false h hx (Or.inr ⟨_, _, rfl⟩)
  obtain ⟨_, M2, rfl, h1, j⟩ := fit_cons i1
  obtain rfl := h1 rfl
  obtain ⟨a', M2, rfl, -, j⟩ := fit_cons j
  obtain ⟨b', M2, rfl, -, j⟩ := fit_cons j
  have hx2 := i2.2.2.2
  have hb' : b' ≠ c0 := ne_of_foot (P := feet C) j hx2 (by simpa using feet_head C (P := []) (Or.inl rfl))
  obtain ⟨M3, z, k1, -, k3⟩ := run_stretch tg true (P := []) C (side false A ^^ tg) false (by simpa using j) hx2 (Or.inl rfl)
  cases k1
  have k3 := k3 (by rw [hC, hp]; rfl)
  obtain ⟨k, m1, m2⟩ := step_gap tg (side false A) a' b' (Ne.symm i2.2.1) hb' i2.2.2.1
  have key1 := i3 (by
    rw [hA]
    exact ⟨_, by rw [step_foot]; exact mem_singleton_self _, k, m1, _, m2, k3⟩)
  refine ⟨key 0 false false false, by cases tg <;> decide, key 1 false false false, ?_, key 3 false false false, ?_, key1⟩
  · show _ ∈ (twoGapK tg).step _ (g a) false
    rw [ga]; cases tg <;> decide
  · show _ ∈ (twoGapK tg).step _ (g b) false
    rw [gb]; cases tg <;> decide

/-! ### A single hexagon -/

theorem oneSix_step : ∀ (p t : Bool) (c : Color), c ≠ c0 → oneSixK.step (5 + 8 * p.toNat) c0 false = [6 + 8 * p.toNat] ∧
    5 + 8 * (p ^^ t).toNat ∈ oneSixK.step (6 + 8 * p.toNat) c t := by decide

theorem run_six : ∀ (A : List Bool) {L : CL} {x : Color} (p : Bool), Fit (feet A) L → Prp x L → side p A = true →
    oneSixK.Run (5 + 8 * p.toNat) L
  | [], L, x, p, hL, hx, hp => by
    cases hL; obtain rfl : p = true := hp; rfl
  | t :: A, L, x, p, hL, hx, hp => by
    obtain ⟨c, M, rfl, h1, h2⟩ := fit_cons hL
    obtain ⟨d, M, rfl, -, h3⟩ := fit_cons h2
    obtain rfl := h1 rfl
    obtain ⟨e1, e2⟩ := oneSix_step p t d (Ne.symm hx.2.1)
    exact ⟨_, by rw [e1]; exact mem_singleton_self _, _, e2, run_six A (p ^^ t) h3 hx.2.2 hp⟩

theorem oneSix_word {A : List Bool} (hp : side false A = true) {L : CL}
    (h : Fit ([(false, true), (false, false), (true, true), (false, false)] ++ feet A) ((c0, false) :: L)) (hx : Prp c0 L) :
    ∃ g : Ren, oneSixK.Lang (rn g L) := by
  obtain ⟨_, _, e, -, h⟩ := fit_cons h
  obtain ⟨-, rfl⟩ := cons.inj e
  obtain ⟨a, M, rfl, -, h⟩ := fit_cons h
  obtain ⟨_, M, rfl, h1, i⟩ := fit_cons h
  obtain ⟨b, M, rfl, -, j⟩ := fit_cons i
  obtain rfl := h1 rfl
  obtain ⟨g, ga, gb⟩ := exists_ren' a (Ne.symm hx.1) b (Ne.symm hx.2.2.1)
  refine ⟨g, 1, by decide, 2, ?_, 3, ?_, 5, ?_, run_six A false (fit_rn g j) (prp_map g (Ren.apply_c0 g) _ _ hx.2.2.2) hp⟩
  · show _ ∈ oneSixK.step _ (g a) false
    rw [ga]; decide
  · show _ ∈ oneSixK.step _ (g c0) true
    rw [Ren.apply_c0]; decide
  · show _ ∈ oneSixK.step _ (g b) false
    rcases gb with gb | gb <;> rw [gb] <;> decide

end Bernhart

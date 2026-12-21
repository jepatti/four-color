import FourColor.Color
import Mathlib.Tactic

/-!
# Franklin's coloring core for the even n − 2 fan (every even m)

Ring positions `0 .. m + 2` (`φ (m + 3) = φ 0`): `0 = h2`, `j + 1 = r_j`, `m + 2 = h1`.
The fives `v 1 .. v m` each touch the hub and ring positions `i, i + 1`.
Franklin's merge `{h, r0, r2, .., rm}` makes every odd position the hub color `φ 1`.
`franklin_ext`: every such ring coloring extends to the hub and the fives, greedily
(Franklin 1922, p. 232).  No Kempe chain.
-/

set_option autoImplicit false

namespace FourColor
namespace Franklin

/-- Ring coloring extends to hub (color `c`) and fives `v 1 .. v m`
(same shape as `Fan.Ext`, with `m = 2T + 1` there). -/
def ExtM (m : ℕ) (φ : ℕ → Color) : Prop :=
  ∃ c : Color, ∃ v : ℕ → Color, c ≠ φ 0 ∧ c ≠ φ (m + 2) ∧
    (∀ i, 1 ≤ i → i ≤ m → v i ≠ c ∧ v i ≠ φ i ∧ v i ≠ φ (i + 1)) ∧
    (∀ i, 1 ≤ i → i < m → v i ≠ v (i + 1)) ∧
    v 1 ≠ φ 0 ∧ v m ≠ φ (m + 2)

/-- Ring colorings compatible with Franklin's merge, `m = 2T`. -/
structure FCompat (T : ℕ) (φ : ℕ → Color) : Prop where
  wrap : φ (2 * T + 3) = φ 0
  proper : ∀ i < 2 * T + 3, φ i ≠ φ (i + 1)
  odd : ∀ k ≤ T, φ (2 * k + 1) = φ 1
  h2 : φ 0 ≠ φ 1
  h1 : φ (2 * T + 2) ≠ φ 1

/-- One pair `v (2k-1), v (2k)` (both avoid hub color `c` and shared ring color `s`). -/
theorem pair_step : ∀ c s b u : Color, s ≠ c → ∃ z z' : Color,
    z ≠ c ∧ z ≠ s ∧ z' ≠ c ∧ z' ≠ s ∧ z ≠ z' ∧ z ≠ b ∧
    (u ≠ c → u ≠ s → u ≠ b → z' ≠ u) := by decide

/-- Valid coloring of the first `T` pairs, with `v 0 = u` the left constraint. -/
def PairOK (c u : Color) (s : ℕ → Color) (T : ℕ) (v : ℕ → Color) : Prop :=
  v 0 = u ∧ (∀ i, 1 ≤ i → i ≤ 2 * T → v i ≠ c ∧ v i ≠ s ((i + 1) / 2)) ∧
    (∀ i < 2 * T, v i ≠ v (i + 1))

/-- **Pair lemma.** The pairs can be colored with last color `≠ b` unless `b = u` and no
pair blocks `u`. -/
theorem pairs (c : Color) (s : ℕ → Color) :
    ∀ T (u b : Color), u ≠ c → (∀ k, 1 ≤ k → k ≤ T → s k ≠ c) →
      ((∃ k, 1 ≤ k ∧ k ≤ T ∧ s k = u) ∨ b ≠ u) →
      ∃ v, PairOK c u s T v ∧ v (2 * T) ≠ b := by
  intro T
  induction T with
  | zero =>
    intro u b _ _ hor
    refine ⟨fun _ => u, ⟨rfl, fun i h1 h2 => by omega, fun i hi => by omega⟩, ?_⟩
    rcases hor with ⟨k, h1, h2, _⟩ | h
    · omega
    · exact fun e => h e.symm
  | succ T ih =>
    intro u b hu hs hor
    have hsT : s (T + 1) ≠ c := hs (T + 1) (by omega) le_rfl
    obtain ⟨z, z', hzc, hzs, hz'c, hz's, hzz, hzb, hz'u⟩ := pair_step c (s (T + 1)) b u hsT
    have hor' : (∃ k, 1 ≤ k ∧ k ≤ T ∧ s k = u) ∨ z' ≠ u := by
      by_cases hk : ∃ k, 1 ≤ k ∧ k ≤ T ∧ s k = u
      · exact Or.inl hk
      · right
        by_cases hsu : s (T + 1) = u
        · rw [← hsu]; exact hz's
        · apply hz'u hu (Ne.symm hsu)
          rcases hor with ⟨k, h1, h2, h3⟩ | h
          · exfalso
            rcases Nat.lt_or_ge k (T + 1) with hlt | hge
            · exact hk ⟨k, h1, by omega, h3⟩
            · exact hsu (by rw [show T + 1 = k by omega]; exact h3)
          · exact fun e => h e.symm
    obtain ⟨v, ⟨hv0, hv, hvv⟩, hvb⟩ :=
      ih u z' hu (fun k h1 h2 => hs k h1 (by omega)) hor'
    refine ⟨fun i => if i = 2 * T + 2 then z else if i = 2 * T + 1 then z' else v i, ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only; rw [if_neg (by omega), if_neg (by omega)]; exact hv0
    · intro i h1 h2
      simp only
      by_cases e2 : i = 2 * T + 2
      · subst e2; rw [if_pos rfl, show (2 * T + 2 + 1) / 2 = T + 1 by omega]; exact ⟨hzc, hzs⟩
      by_cases e1 : i = 2 * T + 1
      · subst e1; rw [if_neg (by omega), if_pos rfl, show (2 * T + 1 + 1) / 2 = T + 1 by omega]
        exact ⟨hz'c, hz's⟩
      rw [if_neg e2, if_neg e1]; exact hv i h1 (by omega)
    · intro i hi
      simp only
      by_cases e1 : i = 2 * T + 1
      · subst e1; rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]; exact Ne.symm hzz
      by_cases e0 : i = 2 * T
      · subst e0; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        exact hvb
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hvv i (by omega)
    · simp only; rw [show 2 * (T + 1) = 2 * T + 2 by ring, if_pos rfl]; exact hzb

/-- **Franklin's core (LEAN-PROVEN, every even m = 2T ≥ 2).** Every ring coloring compatible
with Franklin's merge extends to the hub and the `m` fives. -/
theorem franklin_ext {T : ℕ} (hT : 1 ≤ T) {φ : ℕ → Color} (hφ : FCompat T φ) :
    ExtM (2 * T) φ := by
  have hu : φ 0 ≠ φ 1 := hφ.h2
  have hs : ∀ k, 1 ≤ k → k ≤ T → φ (2 * k) ≠ φ 1 := by
    intro k h1 h2
    rw [← hφ.odd k h2]; exact hφ.proper (2 * k) (by omega)
  have hb : φ (2 * T + 2) ≠ φ 0 := by
    have := hφ.proper (2 * T + 2) (by omega); rwa [hφ.wrap] at this
  obtain ⟨v, ⟨hv0, hv, hvv⟩, hvb⟩ :=
    pairs (φ 1) (fun k => φ (2 * k)) T (φ 0) (φ (2 * T + 2)) hu hs (Or.inr hb)
  refine ⟨φ 1, v, Ne.symm hu, Ne.symm hφ.h1, ?_, ?_, ?_, hvb⟩
  · intro i h1 h2
    obtain ⟨hc, hsi⟩ := hv i h1 h2
    refine ⟨hc, ?_, ?_⟩
    · rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
      · simp only at hsi; rwa [show 2 * ((i + 1) / 2) = i by omega] at hsi
      · rw [hj, hφ.odd j (by omega)]; rw [hj] at hc; exact hc
    · rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [show i + 1 = 2 * j + 1 by omega, hφ.odd j (by omega)]; exact hc
      · simp only at hsi; rwa [show 2 * ((i + 1) / 2) = i + 1 by omega] at hsi
  · intro i h1 h2; exact hvv i (by omega)
  · rw [← hv0]; exact Ne.symm (hvv 0 (by omega))

end Franklin
end FourColor

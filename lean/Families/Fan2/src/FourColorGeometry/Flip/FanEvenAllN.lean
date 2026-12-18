import FourColorGeometry.Flip.FanEvenReducible
import FourColorGeometry.Fan.Even.EvenReducible
import FourColorGeometry.Fan.FanOddReducible
import FourColorGeometry.Fan.FanShape

/-! # The even n − 2 fan is reducible for EVERY even n (LEAN-PROVEN)

`not_embed_fanEven W`: the fan with hub of arity `2W + 6` and `2W + 4` consecutive pentagons
never embeds in a minimal counter-example, for every `W`.  Franklin's merge (1922) is not sparse;
we flip one edge of the minimal counter-example first (`not_embed_reducible_flip_cfg`), color by
Franklin's greedy rule (`franklin_ext`, no Kempe chain), and use the fan's configuration facts
for the three sparse sub-contracts (`fanP_config_facts`). -/

set_option autoImplicit false

namespace FourColor

open _root_.List Hypermap

theorem fdl_congr (W : ℕ) {L L' : List ℕ} (h : ∀ i, i ∈ L ↔ i ∈ L') : fdl W L = fdl W L' := by
  simp only [fdl, ctrmask, ctrmaskRec_congr L L' 0 _ (fun x _ _ => h x)]

theorem mem_ccL' (W i : ℕ) : i ∈ ccL W ↔ (i = 0 ∨ i = 5 ∨ i = 6 ∨ i = 9) ∨
    (∃ a, a < W + 1 ∧ 14 + 6 * a = i) ∨ (∃ a, a < W + 1 ∧ 18 + 6 * W + 2 * a = i) := by
  simp [ccL, or_assoc]

theorem aL_eq (W : ℕ) : fdl W (aL W) = cfcontract (cfFanA W) := by
  apply fdl_congr; intro i
  rw [mem_aL, mem_ccL']
  show _ ↔ i ∈ fccP true false false W
  rw [mem_fccP]
  constructor
  · rintro ⟨(h | h | h | h) | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hne⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by omega, by ring⟩))))
  · rintro ((h | h | h) | ⟨-, h⟩ | ⟨a, ha, rfl⟩ | ⟨h, -⟩ | ⟨a, ha, rfl⟩ | ⟨h, -⟩)
    · exact ⟨Or.inl (Or.inl h), by omega⟩
    · exact ⟨Or.inl (Or.inr (Or.inl h)), by omega⟩
    · exact ⟨Or.inl (Or.inr (Or.inr (Or.inl h))), by omega⟩
    · exact ⟨Or.inl (Or.inr (Or.inr (Or.inr h))), by omega⟩
    · exact ⟨Or.inr (Or.inl ⟨a, ha, rfl⟩), by omega⟩
    · exact absurd h (by decide)
    · exact ⟨Or.inr (Or.inr ⟨a, by omega, by ring⟩), by omega⟩
    · exact absurd h (by decide)

theorem bL_eq (W : ℕ) : fdl W (bL W) = cfcontract (cfFanB W) := by
  apply fdl_congr; intro i
  rw [mem_bL, mem_ccL']
  show _ ↔ i ∈ fccP false false true W
  rw [mem_fccP]
  constructor
  · rintro ⟨(h | h | h | h) | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, hne⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact absurd h hne
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))
    · by_cases haW : a = W
      · subst haW; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by ring⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by omega, by ring⟩))))
  · rintro ((h | h | h) | ⟨h, -⟩ | ⟨a, ha, rfl⟩ | ⟨h, -⟩ | ⟨a, ha, rfl⟩ | ⟨-, h⟩)
    · exact ⟨Or.inl (Or.inl h), by omega⟩
    · exact ⟨Or.inl (Or.inr (Or.inl h)), by omega⟩
    · exact ⟨Or.inl (Or.inr (Or.inr (Or.inl h))), by omega⟩
    · exact absurd h (by decide)
    · exact ⟨Or.inr (Or.inl ⟨a, ha, rfl⟩), by omega⟩
    · exact absurd h (by decide)
    · exact ⟨Or.inr (Or.inr ⟨a, by omega, by ring⟩), by omega⟩
    · exact ⟨Or.inr (Or.inr ⟨W, by omega, by omega⟩), by omega⟩

theorem cL_eq (W : ℕ) : fdl W (cL W) = cfcontract (cfFanC W) := by
  apply fdl_congr; intro i
  rw [mem_cL, mem_ccL']
  show _ ↔ i ∈ fccP false true false W
  rw [mem_fccP]
  constructor
  · rintro (⟨(h | h | h | h) | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, h1, h2⟩ | rfl)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact absurd h h1
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, by omega, by ring⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by ring⟩)))
  · rintro ((h | h | h) | ⟨h, -⟩ | ⟨a, ha, rfl⟩ | ⟨-, h⟩ | ⟨a, ha, rfl⟩ | ⟨h, -⟩)
    · exact Or.inl ⟨Or.inl (Or.inl h), by omega, by omega⟩
    · exact Or.inl ⟨Or.inl (Or.inr (Or.inl h)), by omega, by omega⟩
    · exact Or.inl ⟨Or.inl (Or.inr (Or.inr (Or.inl h))), by omega, by omega⟩
    · exact absurd h (by decide)
    · exact Or.inl ⟨Or.inr (Or.inl ⟨a, ha, rfl⟩), by omega, by omega⟩
    · exact Or.inr (by omega)
    · exact Or.inl ⟨Or.inr (Or.inr ⟨a, by omega, by ring⟩), by omega, by omega⟩
    · exact absurd h (by decide)

/-- **The even n − 2 fan never embeds in a minimal counter-example, for every even hub
arity `n = 2W + 6`** (LEAN-PROVEN, standard axioms). -/
theorem not_embed_fanEven (W : ℕ) {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm}
    {h : (cfmap (cfFanFr W)).Dart → Dm} (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap (cfFanFr W)).map Gm h
      {z | (cfmap (cfFanFr W)).map.Kernel (cfring (cfFanFr W)) z}) : False := by
  obtain ⟨-, hspA, -, hnlA⟩ := fanP_config_facts (b := true) (d := false) (l := false) rfl W
  obtain ⟨-, hspB, -, hnlB⟩ := fanP_config_facts (b := false) (d := false) (l := true) rfl W
  obtain ⟨-, hspC, -, hnlC⟩ := fanP_config_facts (b := false) (d := true) (l := false) rfl W
  refine not_embed_fanEven_of W ?_ ?_ ?_ ?_ ?_ ?_ hmin hpre
  · rw [aL_eq]; exact hspA
  · rw [aL_eq]; exact hnlA
  · rw [bL_eq]; exact hspB
  · rw [bL_eq]; exact hnlB
  · rw [cL_eq]; exact hspC
  · rw [cL_eq]; exact hnlC

end FourColor

namespace FourColor

open Hypermap

/-- **The n − 2 fan lemma for EVERY hub arity n ≥ 6** (LEAN-PROVEN, standard axioms): a face of
arity `n` with `n − 2` consecutive pentagons around it, i.e. the configuration program
`fanProg n`, never embeds in a minimal counter-example.  Odd n: `not_embed_fanOdd`;
even n: `not_embed_fanEven` (flip route + Franklin). -/
theorem not_embed_fan_n2 {n : ℕ} (hn : 6 ≤ n) {cf : Config} (hp : cf.prog = fanProg n)
    {Dm : Type*} [Finite Dm] {Gm : Hypermap Dm} {h : (cfmap cf).Dart → Dm}
    (hmin : Gm.MinimalCounterExample)
    (hpre : Preembedding (cfmap cf).map Gm h {z | (cfmap cf).map.Kernel (cfring cf) z}) : False := by
  obtain ⟨b, c, p⟩ := cf
  simp only at hp
  subst hp
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨W, rfl⟩ : ∃ W, n = 2 * W + 6 := ⟨k - 3, by omega⟩
    exact not_embed_fanEven W hmin hpre
  · obtain ⟨U, rfl⟩ : ∃ U, n = 2 * U + 7 := ⟨k - 3, by omega⟩
    exact not_embed_fanOdd U hmin hpre

end FourColor

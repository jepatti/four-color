import FourColorGeometry.Fan3N.F3Edges

/-! # Face adjacency of the n − 3 fan, every `n = m + 6`, as linear arithmetic -/

namespace FourColor

open _root_.List

/-- Split every disjunction in hypothesis `h` into separate goals. -/
macro "split_hyp3" h:ident : tactic =>
  `(tactic| (revert $h:ident; simp only [or_imp, and_imp, forall_and]; and_intros <;> intros))

/-- Close a disjunctive goal by trying each disjunct with `omega`. -/
macro "pick3" : tactic =>
  `(tactic| ((repeat' (first | (apply Or.inl; omega; done) | (apply Or.inr))) <;> omega))

/-- The edges of the n − 3 fan (positions; hub `m + 7`, end five `m + 8`, run fives
`m + 9 .. 2m + 10`). -/
def FEP3 (m u v : ℕ) : Prop :=
  (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = m + 7) ∨ (u = 1 ∧ v = 2) ∨ (u = m + 6 ∧ v = m + 5) ∨
  (u = m + 6 ∧ v = m + 8) ∨ (u = m + 6 ∧ v = 0) ∨ (u = 0 ∧ v = m + 8) ∨ (u = 0 ∧ v = m + 7) ∨
  (u = 3 ∧ v = 2) ∨ (u = 3 ∧ v = m + 9) ∨ (u = 3 ∧ v = 4) ∨ (u = 2 ∧ v = m + 7) ∨
  (u = 2 ∧ v = m + 9) ∨
  (4 ≤ u ∧ u ≤ m + 4 ∧ (v = u + m + 5 ∨ v = u + m + 6 ∨ v = u + 1)) ∨
  (u = m + 5 ∧ (v = 2 * m + 10 ∨ v = m + 8)) ∨
  (m + 9 ≤ u ∧ u ≤ 2 * m + 10 ∧ v = m + 7) ∨
  (m + 9 ≤ u ∧ u ≤ 2 * m + 9 ∧ v = u + 1) ∨
  (u = 2 * m + 10 ∧ v = m + 8) ∨ (u = m + 7 ∧ v = m + 8)

theorem fep_drop3 {m : ℕ} {e : ℕ × ℕ} (he : e ∈ (fanE m).drop 3) :
    FEP m e.1 e.2 ∧ e.1 ≠ 1 ∧ e.2 ≠ 1 := by
  refine ⟨fep_of_mem (mem_of_mem_drop he), ?_⟩
  simp only [fanE, headE, cons_append, drop_succ_cons, drop_zero, mem_append, mem_cons] at he
  rcases he with he|he|he|he|he|he|he|he|he|he|he|he|he|((he|he)|he|he|he)
  any_goals (first | (subst he; simp [kf]; done) | (subst he; simp [kf]; omega))
  · simp at he
  · obtain ⟨t, ht, h1, h2⟩ := mem_blocksE m _ _ e he
    simp only [kf] at h2; omega
  · rcases mem_ychainE _ _ _ _ e he with ⟨t, ht, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [kf] at h1 h2 <;> omega

theorem pi3_m6 (m : ℕ) : pi3 m (m + 6) = 0 := by simp [pi3]
theorem pi3_zero (m : ℕ) : pi3 m 0 = 1 := by simp [pi3]
theorem pi3_m7 (m : ℕ) : pi3 m (m + 7) = 2 := by simp [pi3]
theorem pi3_mid {m x : ℕ} (h1 : 2 ≤ x) (h2 : x ≤ m + 5) : pi3 m x = x + 1 := by
  unfold pi3; split_ifs <;> omega
theorem pi3_hi {m x : ℕ} (h1 : m + 8 ≤ x) : pi3 m x = x - 1 := by
  unfold pi3; split_ifs <;> omega

theorem fep3_of_mem {m : ℕ} {e : ℕ × ℕ} (he : e ∈ fan3E m) : FEP3 m e.1 e.2 := by
  simp only [fan3E, mem_map, Prod.exists, Prod.map] at he
  obtain ⟨a, b, hab, rfl⟩ := he
  simp only [fanE, headE, cons_append, drop_succ_cons, drop_zero, mem_append, mem_cons] at hab
  simp only
  rcases hab with he|he|he|he|he|he|he|he|he|he|he|he|he|((he|he)|he|he|he)
  any_goals (obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
             simp only [kf, pi3]
             norm_num
             unfold FEP3; first | (simp; done) | (simp; omega))
  · simp at he
  · obtain ⟨t, ht, h1, h2⟩ := mem_blocksE m _ _ (a, b) he
    simp only [kf] at h1 h2
    rw [pi3_mid (by omega) (by omega)]
    rcases h2 with h2 | h2 | h2
    · rw [pi3_hi (by omega)]; unfold FEP3; omega
    · rw [pi3_hi (by omega)]; unfold FEP3; omega
    · rw [pi3_mid (by omega) (by omega)]; unfold FEP3; omega
  any_goals (obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
             simp only [kf]
             rw [pi3_mid (by omega) (by omega), pi3_hi (by omega)]; unfold FEP3; omega)
  · rcases mem_ychainE _ _ _ _ (a, b) he with ⟨t, ht, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [kf] at h1 h2 <;> rw [pi3_hi (by omega), pi3_hi (by omega)] <;> unfold FEP3 <;> omega

theorem blocksE_mem3 (m : ℕ) : ∀ i j t, t < i → (3 + j + t, 4 + j + t) ∈ blocksE m j i
  | 0, _, _, h => by omega
  | i + 1, j, 0, _ => by simp [blocksE]
  | i + 1, j, t + 1, h => by
    have h1 := blocksE_mem3 m i (j + 1) t (by omega)
    simp only [blocksE, mem_cons]
    refine Or.inr (Or.inr (Or.inr ?_))
    convert h1 using 2 <;> omega

theorem ychainE_mem3 (a z : ℕ) : ∀ i s t, t < i → (s + t, s + t + 1) ∈ ychainE a s i z
  | 0, _, _, h => by omega
  | i + 1, s, 0, _ => by simp [ychainE]
  | i + 1, s, t + 1, h => by
    have h1 := ychainE_mem3 a z i (s + 1) t (by omega)
    simp only [ychainE, mem_cons]
    exact Or.inr (Or.inr (by convert h1 using 2 <;> omega))

theorem ychainE_last (a z : ℕ) : ∀ i s, (s + i, z) ∈ ychainE a s i z
  | 0, s => by simp [ychainE]
  | i + 1, s => by
    have h1 := ychainE_last a z i (s + 1)
    simp only [ychainE, mem_cons]
    exact Or.inr (Or.inr (by convert h1 using 2; omega))

/-- Faces `x`, `y` of the n − 3 fan are adjacent. -/
def Adj3 (m x y : ℕ) : Prop := nbr (fan3E m) (fun p => p == y) x = true

theorem adj3_iff {m x y : ℕ} : Adj3 m x y ↔ ∃ e ∈ fan3E m, (e.1 = x ∧ e.2 = y) ∨ (e.2 = x ∧ e.1 = y) := by
  simp [Adj3, nbr, any_eq_true]

theorem adj3_symm {m x y : ℕ} (h : Adj3 m x y) : Adj3 m y x := by
  rw [adj3_iff] at h ⊢; obtain ⟨e, he, h⟩ := h; exact ⟨e, he, by tauto⟩

theorem adj3_of_drop {m a b : ℕ} (h : (a, b) ∈ (fanE m).drop 3) : Adj3 m (pi3 m a) (pi3 m b) :=
  adj3_iff.mpr ⟨_, mem_map_of_mem (f := Prod.map (pi3 m) (pi3 m)) h, Or.inl ⟨rfl, rfl⟩⟩

theorem mem_drop3_blocks {m : ℕ} {e : ℕ × ℕ} (h : e ∈ blocksE m 0 (m + 1)) : e ∈ (fanE m).drop 3 := by
  simp [fanE, headE, h]

theorem mem_drop3_y {m : ℕ} {e : ℕ × ℕ} (h : e ∈ ychainE (kf m 1) (kf m 3) (m + 1) (kf m 2)) :
    e ∈ (fanE m).drop 3 := by
  simp [fanE, headE, h]

set_option hygiene false in
/-- Prove `Adj3 m x y` from a named edge of `fanE` after its first three. -/
macro "adjv" a:term:max b:term:max : tactic =>
  `(tactic| (have hh := adj3_of_drop (m := m) (a := $a) (b := $b) (by simp [fanE, headE, kf])
             simp only [pi3] at hh; norm_num at hh; exact hh))

theorem adj3_of_fep3 {m x y : ℕ} (h : FEP3 m x y) : Adj3 m x y := by
  unfold FEP3 at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h1, h2, h3⟩ |
    ⟨rfl, h3⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · adjv 0 (m + 6)
  · adjv 0 (m + 8)
  · adjv 0 (m + 7)
  · adjv (m + 5) (m + 4)
  · adjv (m + 5) (m + 9)
  · adjv (m + 5) (m + 6)
  · adjv (m + 6) (m + 9)
  · adjv (m + 6) (m + 8)
  · adjv 2 (m + 7)
  · adjv 2 (m + 10)
  · adjv 2 3
  · adjv (m + 7) (m + 8)
  · adjv (m + 7) (m + 10)
  · obtain ⟨t, rfl⟩ : ∃ t, x = 4 + t := ⟨x - 4, by omega⟩
    have hb := blocksE_mem m (m + 1) 0 t (by omega)
    have hc := blocksE_mem3 m (m + 1) 0 t (by omega)
    simp only [kf, add_zero] at hb hc
    have e1 : pi3 m (3 + t) = 4 + t := by rw [pi3_mid (by omega) (by omega)]; omega
    rcases h3 with rfl | rfl | rfl
    · have := adj3_of_drop (mem_drop3_blocks hb.1)
      rwa [e1, pi3_hi (by omega), show m + 7 + (3 + t) - 1 = 4 + t + m + 5 by omega] at this
    · have := adj3_of_drop (mem_drop3_blocks hb.2)
      rwa [e1, pi3_hi (by omega), show m + 7 + (4 + t) - 1 = 4 + t + m + 6 by omega] at this
    · have := adj3_of_drop (mem_drop3_blocks hc)
      rwa [e1, pi3_mid (by omega) (by omega), show 4 + t + 1 = 4 + t + 1 by omega] at this
  · rcases h3 with rfl | rfl
    · have := adj3_of_drop (m := m) (a := m + 4) (b := kf m (m + 4)) (by simp [fanE, headE])
      rwa [pi3_mid (by omega) (by omega), kf, pi3_hi (by omega),
        show m + 7 + (m + 4) - 1 = 2 * m + 10 by omega] at this
    · have := adj3_of_drop (m := m) (a := m + 4) (b := kf m 2) (by simp [fanE, headE])
      rwa [pi3_mid (by omega) (by omega), kf, pi3_hi (by omega)] at this
  · obtain ⟨t, rfl⟩ : ∃ t, x = m + 9 + t := ⟨x - (m + 9), by omega⟩
    have hy := (ychainE_mem (kf m 1) (kf m 2) (m + 1) (kf m 3) t (by omega)).1
    have := adj3_of_drop (mem_drop3_y hy)
    simp only [kf] at this
    rwa [pi3_hi (by omega), pi3_hi (by omega), show m + 7 + 3 + t - 1 = m + 9 + t by omega] at this
  · obtain ⟨t, rfl⟩ : ∃ t, x = m + 9 + t := ⟨x - (m + 9), by omega⟩
    have hy := ychainE_mem3 (kf m 1) (kf m 2) (m + 1) (kf m 3) t (by omega)
    have := adj3_of_drop (mem_drop3_y hy)
    simp only [kf] at this
    rwa [pi3_hi (by omega), pi3_hi (by omega), show m + 7 + 3 + t - 1 = m + 9 + t by omega,
      show m + 7 + 3 + t + 1 - 1 = m + 9 + t + 1 by omega] at this
  · have hy := ychainE_last (kf m 1) (kf m 2) (m + 1) (kf m 3)
    have := adj3_of_drop (mem_drop3_y hy)
    simp only [kf] at this
    rwa [pi3_hi (by omega), pi3_hi (by omega), show m + 7 + 3 + (m + 1) - 1 = 2 * m + 10 by omega] at this
  · have hy := (ychainE_mem (kf m 1) (kf m 2) (m + 1) (kf m 3) 0 (by omega)).2
    have := adj3_of_drop (mem_drop3_y hy)
    simp only [kf] at this
    rwa [pi3_hi (by omega), pi3_hi (by omega)] at this

theorem adj3_iff_fep {m x y : ℕ} : Adj3 m x y ↔ FEP3 m x y ∨ FEP3 m y x := by
  constructor
  · intro h
    rw [adj3_iff] at h
    obtain ⟨e, he, h'⟩ := h
    have := fep3_of_mem he
    rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl this
    · exact Or.inr this
  · rintro (h | h)
    · exact adj3_of_fep3 h
    · exact adj3_symm (adj3_of_fep3 h)

end FourColor

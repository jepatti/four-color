import FourColorGeometry.Fan.FanEdges

/-! # Face adjacency of the fan, every n: membership lemmas for `fanE` -/

namespace FourColor

open _root_.List

/-- Faces `x`, `y` of the fan are adjacent. -/
def Adj (m x y : ℕ) : Prop := nbr (fanE m) (fun p => p == y) x = true

theorem adj_iff {m x y : ℕ} : Adj m x y ↔ ∃ e ∈ fanE m, (e.1 = x ∧ e.2 = y) ∨ (e.2 = x ∧ e.1 = y) := by
  simp [Adj, nbr, any_eq_true]

theorem adj_symm {m x y : ℕ} (h : Adj m x y) : Adj m y x := by
  rw [adj_iff] at h ⊢; obtain ⟨e, he, h⟩ := h; exact ⟨e, he, by tauto⟩

theorem adj_of_mem {m x y : ℕ} (h : (x, y) ∈ fanE m) : Adj m x y := adj_iff.mpr ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩

theorem mem_blocksE (m : ℕ) : ∀ i j e, e ∈ blocksE m j i → ∃ t < i, e.1 = 3 + j + t ∧
    (e.2 = kf m (3 + j + t) ∨ e.2 = kf m (4 + j + t) ∨ e.2 = 4 + j + t)
  | 0, _, _, h => by simp [blocksE] at h
  | i + 1, j, e, h => by
    simp only [blocksE, mem_cons] at h
    rcases h with rfl | rfl | rfl | h
    · exact ⟨0, by omega, by simp, by simp⟩
    · exact ⟨0, by omega, by simp, by simp⟩
    · exact ⟨0, by omega, by simp, by simp⟩
    · obtain ⟨t, ht, h1, h2⟩ := mem_blocksE m i (j + 1) e h
      refine ⟨t + 1, by omega, by rw [h1]; omega, ?_⟩
      simp only [kf] at h2 ⊢; omega

theorem blocksE_mem (m : ℕ) : ∀ i j t, t < i → (3 + j + t, kf m (3 + j + t)) ∈ blocksE m j i ∧
    (3 + j + t, kf m (4 + j + t)) ∈ blocksE m j i
  | 0, _, _, h => by omega
  | i + 1, j, 0, _ => by simp [blocksE]
  | i + 1, j, t + 1, h => by
    obtain ⟨h1, h2⟩ := blocksE_mem m i (j + 1) t (by omega)
    simp only [blocksE, mem_cons]
    refine ⟨Or.inr (Or.inr (Or.inr ?_)), Or.inr (Or.inr (Or.inr ?_))⟩
    · convert h1 using 2 <;> (try simp only [kf]) <;> omega
    · convert h2 using 2 <;> (try simp only [kf]) <;> omega

theorem mem_ychainE (a z : ℕ) : ∀ i s e, e ∈ ychainE a s i z →
    (∃ t ≤ i, e.1 = s + t ∧ e.2 = a) ∨ (∃ t < i, e.1 = s + t ∧ e.2 = s + t + 1) ∨
      (e.1 = s + i ∧ e.2 = z) ∨ (e.1 = a ∧ e.2 = z)
  | 0, s, e, h => by
    simp only [ychainE, mem_cons, not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact Or.inl ⟨0, le_refl _, by simp, rfl⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by simp, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  | i + 1, s, e, h => by
    simp only [ychainE, mem_cons] at h
    rcases h with rfl | rfl | h
    · exact Or.inl ⟨0, by omega, by simp, rfl⟩
    · exact Or.inr (Or.inl ⟨0, by omega, by simp, rfl⟩)
    · rcases mem_ychainE a z i (s + 1) e h with ⟨t, ht, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨h1, h2⟩ | h'
      · exact Or.inl ⟨t + 1, by omega, by omega, h2⟩
      · exact Or.inr (Or.inl ⟨t + 1, by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, h2⟩))
      · exact Or.inr (Or.inr (Or.inr h'))

theorem ychainE_mem (a z : ℕ) : ∀ i s t, t ≤ i → (s + t, a) ∈ ychainE a s i z ∧ (a, z) ∈ ychainE a s i z
  | 0, s, t, h => by obtain rfl : t = 0 := by omega
                     simp [ychainE]
  | i + 1, s, 0, _ => by
    refine ⟨by simp [ychainE], ?_⟩
    simp only [ychainE, mem_cons]; exact Or.inr (Or.inr (ychainE_mem a z i (s + 1) 0 (by omega)).2)
  | i + 1, s, t + 1, h => by
    obtain ⟨h1, h2⟩ := ychainE_mem a z i (s + 1) t (by omega)
    simp only [ychainE, mem_cons]
    exact ⟨Or.inr (Or.inr (by convert h1 using 2; omega)), Or.inr (Or.inr h2)⟩


/-- The edges of `fanE m`, with `kf m j = m + 7 + j` unfolded. -/
def FEP (m u v : ℕ) : Prop :=
  ((u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = m + 7) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = m + 6) ∨ (u = 0 ∧ v = m + 8) ∨
   (u = 0 ∧ v = m + 7) ∨ (u = m + 5 ∧ v = m + 4) ∨ (u = m + 5 ∧ v = m + 9) ∨ (u = m + 5 ∧ v = m + 6) ∨
   (u = m + 6 ∧ v = m + 9) ∨ (u = m + 6 ∧ v = m + 8) ∨ (u = 2 ∧ v = m + 7) ∨ (u = 2 ∧ v = m + 10) ∨
   (u = 2 ∧ v = 3) ∨ (u = m + 7 ∧ v = m + 8) ∨ (u = m + 7 ∧ v = m + 10)) ∨
  (∃ t, t ≤ m ∧ u = 3 + t ∧ (v = m + 10 + t ∨ v = m + 11 + t ∨ v = 4 + t)) ∨
  (u = m + 4 ∧ (v = 2 * m + 11 ∨ v = m + 9)) ∨
  (∃ t, t ≤ m + 1 ∧ u = m + 10 + t ∧ v = m + 8) ∨
  (∃ t, t < m + 1 ∧ u = m + 10 + t ∧ v = m + 11 + t) ∨
  (u = 2 * m + 11 ∧ v = m + 9) ∨ (u = m + 8 ∧ v = m + 9)

theorem fep_of_mem {m : ℕ} {e : ℕ × ℕ} (he : e ∈ fanE m) : FEP m e.1 e.2 := by
  simp only [fanE, headE, mem_append, mem_cons, not_mem_nil, or_false] at he
  rcases he with (he | he) | he | he | he
  · unfold FEP; left
    rcases he with he|he|he|he|he|he|he|he|he|he|he|he|he|he|he|he <;> subst he <;> simp [kf] <;> omega
  · obtain ⟨t, ht, h1, h2⟩ := mem_blocksE m _ _ e he
    refine Or.inr (Or.inl ⟨t, by omega, by omega, ?_⟩); simp only [kf] at h2; omega
  · subst he; unfold FEP; dsimp only [kf]; omega
  · subst he; unfold FEP; dsimp only [kf]; omega
  · unfold FEP
    rcases mem_ychainE _ _ _ _ e he with ⟨t, ht, h1, h2⟩ | ⟨t, ht, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, ?_, ?_⟩))) <;> simp only [kf] at h1 h2 <;> omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t, ht, ?_, ?_⟩)))) <;> simp only [kf] at h1 h2 <;> omega
    · simp only [kf] at h1 h2; omega
    · simp only [kf] at h1 h2; omega

theorem fep_of_adj {m x y : ℕ} (h : Adj m x y) : FEP m x y ∨ FEP m y x := by
  rw [adj_iff] at h
  obtain ⟨e, he, h'⟩ := h
  have := fep_of_mem he
  rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl this
  · exact Or.inr this

/-- The hub's neighbours are ring faces `0`, `m + 6` and kernel faces. -/
theorem hub_nbr {m c : ℕ} (h : Adj m c (kf m 1)) : c = 0 ∨ c = m + 6 ∨ m + 7 ≤ c := by
  simp only [kf] at h
  rcases fep_of_adj h with h | h <;> unfold FEP at h <;>
    rcases h with h | ⟨t, h⟩ | h | ⟨t, h⟩ | ⟨t, h⟩ | h | h <;> omega

/-- Neighbours of a ring face `4 ≤ x ≤ m + 5` that are ring `0`, ring `m + 6` or kernel. -/
theorem adj_ring {m c x : ℕ} (hc : c = 0 ∨ c = m + 6 ∨ m + 7 ≤ c) (hx1 : 4 ≤ x) (hx2 : x ≤ m + 5)
    (h : Adj m c x) : (c = m + 6 ∧ x = m + 5) ∨ (c = kf m x ∧ x ≤ m + 4) ∨
      (c = kf m (x + 1) ∧ x ≤ m + 3) ∨ (c = kf m 2 ∧ m + 4 ≤ x) := by
  simp only [kf]
  rcases fep_of_adj h with h | h <;> unfold FEP at h <;>
    rcases h with h | ⟨t, h⟩ | h | ⟨t, h⟩ | ⟨t, h⟩ | h | h <;> omega

/-- Every ring face has a kernel neighbour adjacent to the hub. -/
theorem ring_kernel_hub (m p : ℕ) (hp : p < m + 7) :
    ∃ k, m + 7 ≤ k ∧ k < 2 * m + 12 ∧ Adj m p k ∧ Adj m k (kf m 1) := by
  have hblk : ∀ t, t ≤ m → (3 + t, kf m (3 + t)) ∈ fanE m := fun t ht => by
    have := (blocksE_mem m (m + 1) 0 t (by omega)).1
    simp only [add_zero] at this
    simp [fanE, this]
  have hy : ∀ t, t ≤ m + 1 → (kf m (3 + t), kf m 1) ∈ fanE m := fun t ht => by
    have := (ychainE_mem (kf m 1) (kf m 2) (m + 1) (kf m 3) t ht).1
    rw [show kf m 3 + t = kf m (3 + t) by simp [kf]; omega] at this
    simp [fanE, this]
  have hz : (kf m 1, kf m 2) ∈ fanE m := by
    have := (ychainE_mem (kf m 1) (kf m 2) (m + 1) (kf m 3) 0 (by omega)).2
    simp [fanE, this]
  by_cases h2 : p ≤ 2
  · refine ⟨kf m 0, by simp [kf], by simp [kf]; omega, ?_, adj_of_mem (by simp [fanE, headE])⟩
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
    · exact adj_of_mem (by simp [fanE, headE])
    · exact adj_of_mem (by simp [fanE, headE])
    · exact adj_of_mem (by simp [fanE, headE])
  by_cases h3 : p ≤ m + 4
  · refine ⟨kf m p, by simp [kf], by simp [kf]; omega, ?_, ?_⟩
    · by_cases hp4 : p ≤ m + 3
      · have := hblk (p - 3) (by omega)
        rw [show 3 + (p - 3) = p by omega] at this
        exact adj_of_mem this
      · obtain rfl : p = m + 4 := by omega
        exact adj_of_mem (by simp [fanE])
    · have := hy (p - 3) (by omega)
      rw [show 3 + (p - 3) = p by omega] at this
      exact adj_of_mem this
  · refine ⟨kf m 2, by simp [kf], by simp [kf]; omega, ?_, adj_symm (adj_of_mem hz)⟩
    rcases (by omega : p = m + 5 ∨ p = m + 6) with rfl | rfl
    · exact adj_of_mem (by simp [fanE, headE])
    · exact adj_of_mem (by simp [fanE, headE])

end FourColor

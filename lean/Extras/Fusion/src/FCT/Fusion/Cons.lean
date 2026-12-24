import FCT.Fusion.Glue

/-! # Consistent sets of ring colorings -/

namespace FCT.Fusion

/-- The four colors. The pairings of the colors are the `c ≠ 0`: `x` goes with `x + c`. -/
abbrev K := ZMod 2 × ZMod 2

/-- Equal or paired. -/
def same (c x y : K) : Prop := x = y ∨ y = x + c
instance (c x y : K) : Decidable (same c x y) := by unfold same; infer_instance

theorem same_refl (c x : K) : same c x x := .inl rfl
theorem same_symm : ∀ {c x y : K}, same c x y → same c y x := by decide
theorem same_trans : ∀ {c x y z : K}, same c x y → same c y z → same c x z := by
  have : ∀ x y c z : K, same c x y → same c y z → same c x z := by decide
  exact fun {c x y z} => this x y c z

/-- `r` can be the chains outside a ring with colors `κ 0, …, κ (n-1)`, for the pairing `c`: they do not cross, hold colors of one pair, and
neighbors on the ring with colors of one pair are in one chain. -/
structure Adm (c : K) (n : ℕ) (κ : ℕ → K) (r : ℕ → ℕ → Prop) : Prop extends NC n r where
  ty : ∀ {i j}, i < n → j < n → r i j → same c (κ i) (κ j)
  adj : ∀ {i}, i + 1 < n → same c (κ i) (κ (i + 1)) → r i (i + 1)
  clo : ∀ {i}, i + 1 = n → same c (κ i) (κ 0) → r i 0

theorem Adm.glue {c : K} {R l : ℕ} (hR : 2 ≤ R) (hl : 2 ≤ l) {C D ρ : ℕ → K} {rc rd : ℕ → ℕ → Prop} (hC : Adm c (R + 1) C rc) (hD : Adm c (l + 1) D rd)
    (e0 : D 0 = C 0) (e1 : ∀ i < R, C (i + 1) = ρ i) (e2 : D 1 = ρ (R - 1)) (e3 : D l = ρ 0) (e4 : ∀ k, R ≤ k → k < R + l - 2 → D (k - R + 2) = ρ k) :
    Adm c (R + l - 2) ρ (jr rc rd R l) := by
  have N := jr_NC hR hl hC.toNC hD.toNC
  have eR : C R = ρ (R - 1) := by rw [← e1 (R - 1) (by omega)]; congr 1; omega
  have eb : C 1 = ρ 0 := e1 0 (by omega)
  have ab : Jab rc rd R l → same c (ρ 0) (ρ (R - 1)) := by
    rintro (h | h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · have := hC.ty (by omega) (by omega) h; rwa [eR, eb] at this
    · have := hD.ty (by omega) (by omega) h; rw [e2, e3] at this; exact same_symm this
    · have h1 := hC.ty (by omega) (by omega) h; have h2 := hD.ty (by omega) (by omega) h'
      rw [eR] at h1; rw [e0, e3] at h2; exact same_trans (same_symm h2) h1
    · have h1 := hD.ty (by omega) (by omega) h; have h2 := hC.ty (by omega) (by omega) h'
      rw [e0, e2] at h1; rw [eb] at h2; exact same_trans (same_symm h2) h1
  have av : Jav rc rd R l → same c (C 0) (ρ (R - 1)) := by
    rintro (h | h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · have := hC.ty (by omega) (by omega) h; rwa [eR] at this
    · have := hD.ty (by omega) (by omega) h; rwa [e0, e2] at this
    · have h1 := hC.ty (by omega) (by omega) h; have h2 := hD.ty (by omega) (by omega) h'
      rw [eR, eb] at h1; rw [e0, e3] at h2; exact same_trans h2 h1
    · have h1 := hD.ty (by omega) (by omega) h; have h2 := hC.ty (by omega) (by omega) h'
      rw [e2, e3] at h1; rw [eb] at h2; exact same_trans h2 (same_symm h1)
  have bv : Jbv rc rd R l → same c (C 0) (ρ 0) := by
    rintro (h | h | ⟨h, h'⟩ | ⟨h, h'⟩)
    · have := hC.ty (by omega) (by omega) h; rwa [eb] at this
    · have := hD.ty (by omega) (by omega) h; rwa [e0, e3] at this
    · have h1 := hC.ty (by omega) (by omega) h; have h2 := hD.ty (by omega) (by omega) h'
      rw [eR, eb] at h1; rw [e0, e2] at h2; exact same_trans h2 (same_symm h1)
    · have h1 := hD.ty (by omega) (by omega) h; have h2 := hC.ty (by omega) (by omega) h'
      rw [e2, e3] at h1; rw [eR] at h2; exact same_trans h2 h1
  -- types against the three shared vertices
  have tC : ∀ {p i}, p < R → i ≤ R → rc (p + 1) i → same c (ρ p) (C i) := fun {p i} hp hi h => by
    have := hC.ty (by omega) (by omega) h; rwa [e1 p hp] at this
  have tD : ∀ {p i}, R ≤ p → p < R + l - 2 → i ≤ l → rd (p - R + 2) i → same c (ρ p) (D i) := fun {p i} hp hp' hi h => by
    have := hD.ty (by omega) (by omega) h; rwa [e4 p hp hp'] at this
  have ta : ∀ {p}, p < R + l - 2 → Ja rc rd R l p → same c (ρ p) (ρ (R - 1)) := fun {p} hp h => by
    unfold Ja at h
    split_ifs at h with hpR
    · rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact eR ▸ tC hpR le_rfl h
      · exact same_trans (eb ▸ tC hpR (by omega) (hC.symm h)) (ab h')
      · exact same_trans (tC hpR (by omega) (hC.symm h)) (av h')
    · rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact e2 ▸ tD (not_lt.1 hpR) hp (by omega) (hD.symm h)
      · exact same_trans (e3 ▸ tD (not_lt.1 hpR) hp le_rfl h) (ab h')
      · exact same_trans (e0 ▸ tD (not_lt.1 hpR) hp (by omega) (hD.symm h)) (av h')
  have tb : ∀ {p}, p < R + l - 2 → Jb rc rd R l p → same c (ρ p) (ρ 0) := fun {p} hp h => by
    unfold Jb at h
    split_ifs at h with hpR
    · rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact eb ▸ tC hpR (by omega) (hC.symm h)
      · exact same_trans (eR ▸ tC hpR le_rfl h) (same_symm (ab h'))
      · exact same_trans (tC hpR (by omega) (hC.symm h)) (bv h')
    · rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact e3 ▸ tD (not_lt.1 hpR) hp le_rfl h
      · exact same_trans (e2 ▸ tD (not_lt.1 hpR) hp (by omega) (hD.symm h)) (same_symm (ab h'))
      · exact same_trans (e0 ▸ tD (not_lt.1 hpR) hp (by omega) (hD.symm h)) (bv h')
  have tv : ∀ {p}, p < R + l - 2 → Jv rc rd R l p → same c (ρ p) (C 0) := fun {p} hp h => by
    unfold Jv at h
    split_ifs at h with hpR
    · rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact tC hpR (by omega) (hC.symm h)
      · exact same_trans (eR ▸ tC hpR le_rfl h) (same_symm (av h'))
      · exact same_trans (eb ▸ tC hpR (by omega) (hC.symm h)) (same_symm (bv h'))
    · rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact e0 ▸ tD (not_lt.1 hpR) hp (by omega) (hD.symm h)
      · exact same_trans (e2 ▸ tD (not_lt.1 hpR) hp (by omega) (hD.symm h)) (same_symm (av h'))
      · exact same_trans (e3 ▸ tD (not_lt.1 hpR) hp le_rfl h) (same_symm (bv h'))
  refine { N with ty := ?_, adj := ?_, clo := ?_ }
  · intro i j hi hj h
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · have := tC h1 (by omega) h3; rwa [e1 j h2] at this
    · have := tD h1 hi (by omega) h3; rwa [e4 j h2 hj] at this
    · exact same_trans (ta hi h) (same_symm (ta hj h'))
    · exact same_trans (tb hi h) (same_symm (tb hj h'))
    · exact same_trans (tv hi h) (same_symm (tv hj h'))
  · intro i hi h
    rcases lt_trichotomy (i + 1) R with h1 | h1 | h1
    · exact .inl ⟨by omega, h1, hC.adj (by omega) (by rwa [e1 i (by omega), e1 (i + 1) h1])⟩
    · -- from `a` to the first new vertex
      refine .inr (.inr (.inl ⟨?_, ?_⟩))
      · rw [Ja, ite_eq_left (by omega), h1]; exact .inl (hC.refl _)
      · rw [Ja, ite_eq_right (by omega), h1]
        refine .inl ?_
        have := hD.adj (i := 1) (by omega) (by rw [e2, show 1 + 1 = R - R + 2 by omega, e4 R le_rfl (by omega)]; subst h1; simpa using h)
        simpa using this
    · refine .inr (.inl ⟨by omega, by omega, ?_⟩)
      have := hD.adj (i := i - R + 2) (by omega) (by rw [show i - R + 2 + 1 = i + 1 - R + 2 by omega, e4 i (by omega) (by omega), e4 (i + 1) (by omega) hi]; exact h)
      rwa [show i - R + 2 + 1 = i + 1 - R + 2 by omega] at this
  · intro i hi h
    refine .inr (.inr (.inr (.inl ⟨?_, ?_⟩)))
    · rcases lt_or_ge i R with h1 | h1
      · -- nothing between `a` and `b`
        have hl2 : l = 2 := by omega
        have hiR : i = R - 1 := by omega
        rw [Jb, ite_eq_left h1]
        refine .inr (.inl ⟨by rw [show i + 1 = R by omega]; exact hC.refl _, .inr (.inl ?_)⟩)
        have := hD.adj (i := 1) (by omega) (by rw [e2, show 1 + 1 = l by omega, e3, ← hiR]; exact h)
        rwa [show 1 + 1 = l by omega] at this
      · rw [Jb, ite_eq_right (by omega)]
        refine .inl ?_
        have := hD.adj (i := i - R + 2) (by omega) (by rw [show i - R + 2 + 1 = l by omega, e4 i h1 (by omega), e3]; exact h)
        rwa [show i - R + 2 + 1 = l by omega] at this
    · rw [Jb, ite_eq_left (by omega)]; exact .inl (hC.refl _)

end FCT.Fusion

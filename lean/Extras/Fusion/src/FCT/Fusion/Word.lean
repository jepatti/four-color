import FCT.Fusion.Cons

/-! # Consistent sets of words -/

namespace FCT.Fusion

/-- Swap the colors of the pairing `c` where `s` holds. -/
def sw (c : K) (s : ℕ → Bool) (κ : List K) : List K := κ.mapIdx fun i x => if s i then x + c else x

/-- `D` is **consistent**: for each coloring in `D` and each pairing there are chains outside the ring such that swapping any of them stays in `D`. -/
def Cons (D : List K → Prop) : Prop :=
  ∀ κ, D κ → ∀ c, c ≠ 0 → ∃ r, Adm c κ.length (fun i => κ.getD i 0) r ∧
    ∀ s : ℕ → Bool, (∀ i j, i < κ.length → j < κ.length → r i j → s i = s j) → D (sw c s κ)

/-- Neighbors on the ring have different colors. -/
def Ring (w : List K) : Prop := (w ++ w.head?.toList).IsChain (· ≠ ·)

/-- **D-reducible**: every consistent set of ring colorings holds one that extends. -/
def DRed (n : ℕ) (Ext : List K → Prop) : Prop :=
  ∀ D : List K → Prop, Cons D → (∀ w, D w → w.length = n ∧ Ring w) → (∃ w, D w) → ∃ w, D w ∧ Ext w

theorem getD_app (l m : List K) (d : K) (i : ℕ) (h : i < l.length) : (l ++ m).getD i d = l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
theorem getD_app' (l m : List K) (d : K) (i : ℕ) (h : l.length ≤ i) : (l ++ m).getD i d = m.getD (i - l.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

/-! ## Gluing -/

/-- Colorings of the ring `b … a α` that agree with some color of `v` in both sets. -/
def glue (C D : List K → Prop) (w : List K) : Prop :=
  ∃ v a b mid α, w = b :: (mid ++ a :: α) ∧ C (v :: b :: (mid ++ [a])) ∧ D (v :: a :: (α ++ [b]))

theorem cons_glue {C D : List K → Prop} (hC : Cons C) (hD : Cons D) : Cons (glue C D) := by
  rintro _ ⟨v, a, b, mid, α, rfl, h1, h2⟩ c hc
  obtain ⟨rc, ac, fc⟩ := hC _ h1 c hc
  obtain ⟨rd, ad, fd⟩ := hD _ h2 c hc
  obtain ⟨R, hR⟩ : ∃ R, R = mid.length + 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = α.length + 2 := ⟨_, rfl⟩
  have lC : (v :: b :: (mid ++ [a])).length = R + 1 := by simp [hR]
  have lD : (v :: a :: (α ++ [b])).length = l + 1 := by simp [hl]
  have lw : (b :: (mid ++ a :: α)).length = R + l - 2 := by simp [hR, hl]; omega
  rw [lC] at ac fc; rw [lD] at ad fd; rw [lw]
  have w1 : b :: (mid ++ a :: α) = (b :: (mid ++ [a])) ++ α := by simp
  have l1 : (b :: (mid ++ [a])).length = R := by simp [hR]
  refine ⟨jr rc rd R l, Adm.glue (by omega) (by omega) ac ad (by simp) ?_ ?_ ?_ ?_, ?_⟩
  · intro i hi
    rw [w1, getD_app _ _ _ _ (by rw [l1]; exact hi)]; simp
  · rw [show R - 1 = mid.length + 1 by omega]; simp
  · rw [hl]; simp [List.getD_eq_getElem?_getD]
  · intro k hk hk'
    rw [w1, getD_app' _ _ _ _ (by rw [l1]; exact hk), l1]
    simp only [List.getD_cons_succ]
    rw [getD_app _ _ _ _ (by omega)]
  · intro s hs
    have N := jr_NC (by omega : 2 ≤ R) (by omega : 2 ≤ l) ac.toNC ad.toNC
    have rfc := ac.refl
    have rfd := ad.refl
    -- the color of `v` after the swap
    obtain ⟨t, ht⟩ : ∃ t : Bool, ∀ p < R + l - 2, Jv rc rd R l p → s p = t := by
      by_cases h : ∃ p < R + l - 2, Jv rc rd R l p
      · obtain ⟨p, hp, h⟩ := h
        exact ⟨s p, fun q hq h' => hs q p hq hp (.inr (.inr (.inr (.inr ⟨h', h⟩))))⟩
      · exact ⟨false, fun q hq h' => absurd ⟨q, hq, h'⟩ h⟩
    let sC : ℕ → Bool := fun i => if i = 0 then t else s (i - 1)
    let sD : ℕ → Bool := fun i => if i = 0 then t else if i = 1 then s (R - 1) else if i = l then s 0 else s (R + i - 2)
    have hsC : ∀ i j, i < R + 1 → j < R + 1 → rc i j → sC i = sC j := by
      have key : ∀ j, 1 ≤ j → j < R + 1 → rc 0 j → s (j - 1) = t := fun j h1 h2 h =>
        ht _ (by omega) (by rw [Jv, ite_eq_left (by omega), show j - 1 + 1 = j by omega]; exact .inl h)
      intro i j hi hj h
      rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rfl
      · simp only [sC, ite_true, hj0.ne', ite_false]; exact (key j hj0 hj h).symm
      · simp only [sC, ite_true, hi0.ne', ite_false]; exact key i hi0 hi (ac.symm h)
      · simp only [sC, hi0.ne', hj0.ne', ite_false]
        exact hs _ _ (by omega) (by omega) (.inl ⟨by omega, by omega, by rwa [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega]⟩)
    have hsD : ∀ i j, i < l + 1 → j < l + 1 → rd i j → sD i = sD j := by
      -- where a position of the second ring is on the glued one
      let q : ℕ → ℕ := fun i => if i = 1 then R - 1 else if i = l then 0 else R + i - 2
      have qlt : ∀ i, 1 ≤ i → i < l + 1 → q i < R + l - 2 := fun i h1 h2 => by simp only [q]; split_ifs <;> omega
      have sq : ∀ i, 1 ≤ i → sD i = s (q i) := fun i h1 => by simp only [sD, q]; split_ifs <;> first | omega | rfl
      have qv : ∀ i, 1 ≤ i → i < l + 1 → rd 0 i → Jv rc rd R l (q i) := fun i h1 h2 h => by
        simp only [q]
        split_ifs with e1 e2
        · subst e1; rw [Jv, ite_eq_left (by omega), show R - 1 + 1 = R by omega]; exact .inr (.inl ⟨rfc _, .inr (.inl h)⟩)
        · subst e2; rw [Jv, ite_eq_left (by omega)]; exact .inr (.inr ⟨rfc _, .inr (.inl h)⟩)
        · rw [Jv, ite_eq_right (by omega), show R + i - 2 - R + 2 = i by omega]; exact .inl h
      have qa : ∀ i, 1 ≤ i → i < l + 1 → rd 1 i → Ja rc rd R l (q i) := fun i h1 h2 h => by
        simp only [q]
        split_ifs with e1 e2
        · rw [Ja, ite_eq_left (by omega), show R - 1 + 1 = R by omega]; exact .inl (rfc _)
        · subst e2; rw [Ja, ite_eq_left (by omega)]; exact .inr (.inl ⟨rfc _, .inr (.inl h)⟩)
        · rw [Ja, ite_eq_right (by omega), show R + i - 2 - R + 2 = i by omega]; exact .inl h
      have qb : ∀ i, 1 ≤ i → i < l + 1 → rd i l → Jb rc rd R l (q i) := fun i h1 h2 h => by
        simp only [q]
        split_ifs with e1 e2
        · subst e1; rw [Jb, ite_eq_left (by omega), show R - 1 + 1 = R by omega]; exact .inr (.inl ⟨rfc _, .inr (.inl h)⟩)
        · rw [Jb, ite_eq_left (by omega)]; exact .inl (rfc _)
        · rw [Jb, ite_eq_right (by omega), show R + i - 2 - R + 2 = i by omega]; exact .inl h
      intro i j hi hj h
      rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rfl
      · rw [sq j hj0, ht _ (qlt j hj0 hj) (qv j hj0 hj h)]; rfl
      · rw [sq i hi0, ht _ (qlt i hi0 hi) (qv i hi0 hi (ad.symm h))]; rfl
      · rw [sq i hi0, sq j hj0]
        refine hs _ _ (qlt i hi0 hi) (qlt j hj0 hj) ?_
        by_cases a1 : i = 1
        · subst a1; exact .inr (.inr (.inl ⟨qa 1 le_rfl hi (rfd _), qa j hj0 hj h⟩))
        by_cases a2 : j = 1
        · subst a2; exact .inr (.inr (.inl ⟨qa i hi0 hi (ad.symm h), qa 1 le_rfl hj (rfd _)⟩))
        by_cases a3 : i = l
        · rw [a3] at h ⊢; exact .inr (.inr (.inr (.inl ⟨qb l (by omega) (by omega) (rfd _), qb j hj0 hj (ad.symm h)⟩)))
        by_cases a4 : j = l
        · rw [a4] at h ⊢; exact .inr (.inr (.inr (.inl ⟨qb i hi0 hi h, qb l (by omega) (by omega) (rfd _)⟩)))
        simp only [q, a1, a2, a3, a4, ite_false]
        exact .inr (.inl ⟨by omega, by omega, by rwa [show R + i - 2 - R + 2 = i by omega, show R + j - 2 - R + 2 = j by omega]⟩)
    have f1 := fc sC hsC
    have f2 := fd sD hsD
    refine ⟨if t then v + c else v, if s (R - 1) then a + c else a, if s 0 then b + c else b, mid.mapIdx fun i x => if s (i + 1) then x + c else x,
      α.mapIdx fun i x => if s (R + i) then x + c else x, ?_, ?_, ?_⟩
    · simp only [sw, List.mapIdx_cons, List.mapIdx_append, hR]
      have e' : ∀ i, i + 1 + mid.length + 1 = mid.length + 2 + i := fun i => by omega
      simp [e']
    · convert f1 using 1
      simp only [sw, List.mapIdx_cons, List.mapIdx_append, hR]
      simp [sC]
    · convert f2 using 1
      simp only [sw, List.mapIdx_cons, List.mapIdx_append]
      have h3 : ∀ i, i < α.length → sD (i + 1 + 1) = s (R + i) := fun i hi => by
        simp only [sD]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1
      have h4 : sD (α.length + 2) = s 0 := by simp only [sD]; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hl.symm]
      have h5 : sD 1 = s (R - 1) := rfl
      have h6 : sD 0 = t := rfl
      have h7 : (α.mapIdx fun i x => if s (R + i) then x + c else x) = α.mapIdx fun i x => if sD (i + 1 + 1) then x + c else x := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.getElem_mapIdx]; rw [h3 i (by simpa using hi)]
      rw [h7]
      simp [h4, h5, h6]

/-! ## Turning a ring -/

theorem cons_turn {D : List K → Prop} (hD : Cons D) : Cons fun w => ∃ x t, w = t ++ [x] ∧ D (x :: t) := by
  rintro _ ⟨x, t, rfl, h⟩ c hc
  obtain ⟨r, a, f⟩ := hD _ h c hc
  obtain ⟨n, hn⟩ : ∃ n, n = t.length := ⟨_, rfl⟩
  rw [List.length_cons, ← hn] at a f
  rw [List.length_append, List.length_singleton, ← hn]
  let ρ : ℕ → ℕ := fun i => if i < n then i + 1 else 0
  have val : ∀ i < n + 1, (t ++ [x]).getD i 0 = (x :: t).getD (ρ i) 0 := fun i hi => by
    simp only [ρ]
    split_ifs with h1
    · rw [getD_app _ _ _ _ (by omega), List.getD_cons_succ]
    · obtain rfl : i = n := by omega
      rw [hn]; simp [List.getD_eq_getElem?_getD]
  have lt : ∀ i, ρ i < n + 1 := fun i => by simp only [ρ]; split_ifs <;> omega
  refine ⟨fun i j => r (ρ i) (ρ j), ⟨⟨fun _ => a.refl _, fun h => a.symm h, fun h h' => a.trans h h', ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro i j k m h1 h2 h3 h4 h5 h6
    by_cases hm : m < n
    · simp only [ρ, hm, show i < n by omega, show j < n by omega, show k < n by omega, ite_true] at h5 h6 ⊢
      exact a.nc (by omega) (by omega) (by omega) (by omega) h5 h6
    · have e4 : ρ m = 0 := by simp only [ρ, hm, ite_false]
      by_cases hk : k < n
      · simp only [e4] at h6
        simp only [ρ, hk, show i < n by omega, show j < n by omega, ite_true] at h5 h6 ⊢
        have := a.nc (a := 0) (b := i + 1) (c := j + 1) (d := k + 1) (by omega) (by omega) (by omega) (by omega) (a.symm h6) h5
        exact a.trans (a.symm this) (a.symm h6)
      · have e3 : ρ k = 0 := by simp only [ρ, hk, ite_false]
        rw [e3] at h5; rw [e4] at h6; exact a.trans h5 (a.symm h6)
  · intro i j hi hj h
    show same c ((t ++ [x]).getD i 0) ((t ++ [x]).getD j 0)
    rw [val i hi, val j hj]; exact a.ty (lt i) (lt j) h
  · intro i hi h
    replace h : same c ((t ++ [x]).getD i 0) ((t ++ [x]).getD (i + 1) 0) := h
    rw [val i (by omega), val (i + 1) hi] at h
    have e1 : ρ i = i + 1 := by simp only [ρ]; rw [ite_eq_left (by omega)]
    by_cases h1 : i + 1 < n
    · have e2 : ρ (i + 1) = i + 1 + 1 := by simp only [ρ]; rw [ite_eq_left h1]
      show r (ρ i) (ρ (i + 1))
      rw [e1, e2] at h ⊢; exact a.adj (by omega) h
    · have e2 : ρ (i + 1) = 0 := by simp only [ρ]; rw [ite_eq_right h1]
      show r (ρ i) (ρ (i + 1))
      rw [e1, e2] at h ⊢; exact a.clo (by omega) h
  · intro i hi h
    obtain rfl : i = n := by omega
    replace h : same c ((t ++ [x]).getD i 0) ((t ++ [x]).getD 0 0) := h
    rw [val i (by omega), val 0 (by omega)] at h
    show r (ρ i) (ρ 0)
    have e1 : ρ i = 0 := by simp [ρ]
    rw [e1] at h ⊢
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · have : ρ 0 = 0 := by simp [ρ, h0]
      rw [this]; exact a.refl _
    · have : ρ 0 = 0 + 1 := by simp [ρ, h0]
      rw [this] at h ⊢; exact a.adj (by omega) h
  · intro s hs
    let s' : ℕ → Bool := fun i => if i = 0 then s n else s (i - 1)
    have h1 : ∀ i, 0 < i → i < n + 1 → ρ (i - 1) = i := fun i h1 h2 => by simp only [ρ]; rw [ite_eq_left (by omega)]; omega
    have h0 : ρ n = 0 := by simp [ρ]
    have := f s' (by
      intro i j hi hj h
      rcases Nat.eq_zero_or_pos i with rfl | hi0 <;> rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rfl
      · simp only [s', ite_true, hj0.ne', ite_false]; exact hs _ _ (by omega) (by omega) (by show r (ρ n) (ρ (j - 1)); rwa [h0, h1 j hj0 hj])
      · simp only [s', ite_true, hi0.ne', ite_false]; exact hs _ _ (by omega) (by omega) (by show r (ρ (i - 1)) (ρ n); rwa [h0, h1 i hi0 hi])
      · simp only [s', hi0.ne', hj0.ne', ite_false]; exact hs _ _ (by omega) (by omega) (by show r (ρ (i - 1)) (ρ (j - 1)); rwa [h1 i hi0 hi, h1 j hj0 hj]))
    refine ⟨if s n then x + c else x, t.mapIdx fun i x => if s i then x + c else x, ?_, ?_⟩
    · simp [sw, List.mapIdx_append, hn]
    · convert this using 1; simp [sw, List.mapIdx_cons, s']

theorem cons_turn_n (n : ℕ) : ∀ {D : List K → Prop}, (∀ w, D w → n ≤ w.length) → Cons D → Cons fun w => ∃ p q, p.length = n ∧ w = q ++ p ∧ D (p ++ q) := by
  induction n with
  | zero =>
    intro D _ hD
    convert hD using 2 with w
    constructor
    · rintro ⟨p, q, h, rfl, h'⟩; obtain rfl := List.length_eq_zero_iff.1 h; simpa using h'
    · exact fun h => ⟨[], w, rfl, by simp, by simpa using h⟩
  | succ n ih =>
    intro D hl hD
    convert ih (fun w h => ?_) (cons_turn hD) using 2 with w
    swap
    · obtain ⟨x, t, rfl, h⟩ := h; have := hl _ h; simp at this ⊢; omega
    constructor
    · rintro ⟨p, q, h, rfl, h'⟩
      cases p with
      | nil => simp at h
      | cons x p => exact ⟨p, q ++ [x], by simpa using h, by simp, x, p ++ q, by simp, by simpa using h'⟩
    · rintro ⟨p, q, h, rfl, x, t, e, h'⟩
      rcases List.eq_nil_or_concat q with rfl | ⟨q, z, rfl⟩
      · have := hl _ h'
        have := congrArg List.length e
        simp at this
        simp at *; omega
      · rw [List.concat_eq_append, ← List.append_assoc] at e
        obtain ⟨rfl, e2⟩ := List.append_inj' e rfl
        obtain rfl : z = x := by simpa using e2
        exact ⟨z :: p, q, by simp [h], by simp, by simpa using h'⟩

/-! ## Renaming colors -/

theorem perm_pair : ∀ (σ : Equiv.Perm K) (c : K), c ≠ 0 → ∃ d, d ≠ 0 ∧ ∀ x, σ (x + c) = σ x + d := by decide +kernel

theorem cons_perm {D : List K → Prop} (hD : Cons D) : Cons fun w => ∃ σ : Equiv.Perm K, D (w.map σ) := by
  rintro w ⟨σ, h⟩ c hc
  obtain ⟨d, hd, e⟩ := perm_pair σ c hc
  obtain ⟨r, a, f⟩ := hD _ h d hd
  rw [List.length_map] at a f
  have sm : ∀ x y, same c x y ↔ same d (σ x) (σ y) := fun x y => by
    unfold same; rw [← e, σ.injective.eq_iff, σ.injective.eq_iff]
  have val : ∀ i < w.length, (w.map σ).getD i 0 = σ (w.getD i 0) := fun i hi => by
    simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨r, { a.toNC with ty := ?_, adj := ?_, clo := ?_ }, fun s hs => ⟨σ, ?_⟩⟩
  · intro i j hi hj h; have := a.ty hi hj h; rwa [val i hi, val j hj, ← sm] at this
  · intro i hi h; exact a.adj hi (by rwa [val i (by omega), val _ hi, ← sm])
  · intro i hi h; exact a.clo hi (by rwa [val i (by omega), val 0 (by omega), ← sm])
  · convert f s hs using 1
    refine List.ext_getElem (by simp [sw]) fun i hi _ => ?_
    simp only [sw, List.getElem_map, List.getElem_mapIdx]; split_ifs <;> simp [e]

end FCT.Fusion

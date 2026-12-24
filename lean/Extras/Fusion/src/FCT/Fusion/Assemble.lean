import FCT.Fusion.Wheel

/-! # Gluing one set into each gap of a central ring -/

namespace FCT.Fusion

/-! ## Rings under gluing and turning -/

theorem ring_glue {C D : List K → Prop} (hC : ∀ w, C w → Ring w) (hD : ∀ w, D w → Ring w) (w : List K) (h : glue C D w) : Ring w := by
  obtain ⟨v, a, b, mid, α, rfl, h1, h2⟩ := h
  have r1 : (v :: b :: (mid ++ [a]) ++ [v]).IsChain (· ≠ ·) := hC _ h1
  have r2 : (v :: a :: (α ++ [b]) ++ [v]).IsChain (· ≠ ·) := hD _ h2
  have s1 : (b :: (mid ++ [a])).IsChain (· ≠ ·) := r1.infix ⟨[v], [v], by simp⟩
  have s2 : (a :: (α ++ [b])).IsChain (· ≠ ·) := r2.infix ⟨[v], [v], by simp⟩
  show (b :: (mid ++ a :: α) ++ [b]).IsChain (· ≠ ·)
  have : b :: (mid ++ a :: α) ++ [b] = (b :: mid) ++ a :: (α ++ [b]) := by simp
  rw [this, List.isChain_split]
  exact ⟨by simpa using s1, s2⟩

theorem ring_app {p q : List K} (h : Ring (p ++ q)) : Ring (q ++ p) := by
  cases p with
  | nil => simpa using h
  | cons x p =>
    cases q with
    | nil => simpa using h
    | cons y q =>
      have h' : (x :: p ++ y :: q ++ [x]).IsChain (· ≠ ·) := h
      show (y :: q ++ x :: p ++ [y]).IsChain (· ≠ ·)
      have e1 : x :: p ++ y :: q ++ [x] = (x :: p) ++ y :: (q ++ [x]) := by simp
      have e2 : y :: q ++ x :: p ++ [y] = (y :: q) ++ x :: (p ++ [y]) := by simp
      rw [e1, List.isChain_split] at h'
      rw [e2, List.isChain_split]
      exact ⟨by simpa using h'.2, by simpa using h'.1⟩

/-! ## Segments -/

variable (ρ : ℕ → List K) (c : ℕ → K) (α : ℕ → List K)

/-- The `n` runs from `k` on, each followed by the color of its gap. -/
def runs : ℕ → ℕ → List K
  | _, 0 => []
  | k, n + 1 => ρ k ++ c k :: runs (k + 1) n

/-- The first `k` runs, each followed by its arc. -/
def arcs : ℕ → List K
  | 0 => []
  | k + 1 => arcs k ++ ρ k ++ α k

/-- The first vertex after arc `i`. -/
def nxt (t i : ℕ) : K := (ρ (if i + 1 < t then i + 1 else 0)).headD 0

/-- The ring of sector `i`. -/
def sect (t i : ℕ) : List K := c i :: (ρ i).getLastD 0 :: (α i ++ [nxt ρ t i])

variable {ρ c α}

theorem runs_congr {ρ' c'} {n k : ℕ} (h : ∀ i, k ≤ i → i < k + n → ρ i = ρ' i ∧ c i = c' i) : runs ρ c k n = runs ρ' c' k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => rw [runs, runs, (h k le_rfl (by omega)).1, (h k le_rfl (by omega)).2, ih fun i h1 h2 => h i (by omega) (by omega)]

theorem arcs_congr {α'} {k : ℕ} (h : ∀ i < k, α i = α' i) : arcs ρ α k = arcs ρ α' k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [arcs, arcs, h k (by omega), ih fun i hi => h i (by omega)]

theorem runs_len {r : ℕ → ℕ} {n k : ℕ} (h : ∀ i, k ≤ i → i < k + n → (ρ i).length = r i) : (runs ρ c k n).length = n + ∑ i ∈ Finset.range n, r (k + i) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [runs, List.length_append, List.length_cons, ih fun i h1 h2 => h i (by omega) (by omega), h k le_rfl (by omega), Finset.sum_range_succ']
    simp only [show ∀ i, k + 1 + i = k + (i + 1) by intro i; omega, Nat.add_zero]; omega

theorem parse {r : ℕ → ℕ} : ∀ (n k : ℕ) (w : List K), w.length = n + ∑ i ∈ Finset.range n, r (k + i) →
    ∃ ρ c, (∀ i, k ≤ i → i < k + n → (ρ i).length = r i) ∧ w = runs ρ c k n := by
  intro n
  induction n with
  | zero => intro k w h; exact ⟨fun _ => [], fun _ => 0, fun i _ _ => by omega, List.length_eq_zero_iff.1 (by simpa using h)⟩
  | succ n ih =>
    intro k w h
    rw [Finset.sum_range_succ'] at h
    rw [Finset.sum_congr rfl fun i _ => show r (k + (i + 1)) = r (k + 1 + i) by congr 1; omega] at h
    have h : w.length = n + 1 + (∑ i ∈ Finset.range n, r (k + 1 + i) + r k) := h
    obtain ⟨x, u, e⟩ : ∃ x u, w.drop (r k) = x :: u := by
      cases e : w.drop (r k) with
      | nil => have := congrArg List.length e; simp at this; omega
      | cons x u => exact ⟨x, u, rfl⟩
    have lu : u.length = n + ∑ i ∈ Finset.range n, r (k + 1 + i) := by
      have := congrArg List.length e; simp at this; omega
    obtain ⟨ρ, c, h1, h2⟩ := ih (k + 1) u lu
    refine ⟨fun i => if i = k then w.take (r k) else ρ i, fun i => if i = k then x else c i, fun i h3 h4 => ?_, ?_⟩
    · by_cases e' : i = k
      · subst e'; simp; omega
      · simp only [e', ite_false]; exact h1 i (by omega) (by omega)
    · rw [runs, runs_congr (ρ' := ρ) (c' := c) fun i h3 h4 => ⟨ite_eq_right (by omega), ite_eq_right (by omega)⟩, ← h2]
      simp only [ite_true]
      rw [← e, List.take_append_drop]

/-! ## The assembly -/

section
variable {t : ℕ} {r l : ℕ → ℕ} {Z : List K → Prop} {D : ℕ → List K → Prop}

/-- What is known after gluing into the first `k` gaps. -/
structure Good (r l : ℕ → ℕ) (Z : List K → Prop) (D : ℕ → List K → Prop) (t k : ℕ) (ρ : ℕ → List K) (c : ℕ → K) (α : ℕ → List K) : Prop where
  len : ∀ i < t, (ρ i).length = r i
  cen : Z (runs ρ c 0 t)
  arc : ∀ i < k, (α i).length = l i ∧ D i (sect ρ c α t i)

theorem mid_split {M : List K} (h : 2 ≤ M.length) : ∃ b mid a, M = b :: (mid ++ [a]) := by
  cases M with
  | nil => simp at h
  | cons b M =>
    rcases List.eq_nil_or_concat M with rfl | ⟨mid, a, rfl⟩
    · simp at h
    · exact ⟨b, mid, a, by simp⟩

theorem arcs_head (h0 : ρ 0 ≠ []) (k : ℕ) (s : List K) : (arcs ρ α k ++ ρ k ++ s).headD 0 = (ρ 0).headD 0 := by
  induction k generalizing s with
  | zero => cases h : ρ 0 with
    | nil => exact absurd h h0
    | cons x u => simp [arcs]
  | succ k ih => rw [arcs]; simpa using ih (α k ++ (ρ (k + 1) ++ s))

theorem last_app {M s : List K} (hs : s ≠ []) : (M ++ s).getLastD 0 = s.getLastD 0 := by
  rcases List.eq_nil_or_concat s with rfl | ⟨u, x, rfl⟩
  · exact absurd rfl hs
  · simp [List.concat_eq_append, ← List.append_assoc]

theorem step (hr : ∀ i < t, 1 ≤ r i) (h1t : t = 1 → 2 ≤ r 0) {k n : ℕ} (hk : k + (n + 1) = t) (hD : Cons (D k)) (hDl : ∀ w, D k w → w.length = l k + 3) (hDr : ∀ w, D k w → Ring w)
    {ρ₀ c₀ α₀} (g₀ : Good r l Z D t t ρ₀ c₀ α₀) {T : List K → Prop} (hT : Cons T) (hTr : ∀ w, T w → Ring w) (hTf : ∀ w, T w → ∃ ρ c α, Good r l Z D t k ρ c α ∧ w = runs ρ c k (n + 1) ++ arcs ρ α k)
    (hT0 : T (runs ρ₀ c₀ k (n + 1) ++ arcs ρ₀ α₀ k)) :
    ∃ T : List K → Prop, Cons T ∧ (∀ w, T w → Ring w) ∧ (∀ w, T w → ∃ ρ c α, Good r l Z D t (k + 1) ρ c α ∧ w = runs ρ c (k + 1) n ++ arcs ρ α (k + 1)) ∧
      T (runs ρ₀ c₀ (k + 1) n ++ arcs ρ₀ α₀ (k + 1)) := by
  have ne : ∀ {ρ : ℕ → List K}, (∀ i < t, (ρ i).length = r i) → ∀ i < t, ρ i ≠ [] := fun h i hi e => by
    have := h i hi; have := hr i hi; rw [e] at *; simp at *; omega
  -- the ends of the part that stays
  have hd : ∀ {ρ c α}, (∀ i < t, (ρ i).length = r i) → (runs ρ c (k + 1) n ++ (arcs ρ α k ++ ρ k)).headD 0 = nxt ρ t k := by
    intro ρ c α h
    unfold nxt
    cases n with
    | zero =>
      rw [ite_eq_right (by omega), runs, List.nil_append]
      simpa using arcs_head (ne h 0 (by omega)) k []
    | succ n =>
      rw [ite_eq_left (by omega), runs]
      cases e : ρ (k + 1) with
      | nil => exact absurd e (ne h _ (by omega))
      | cons x u => simp
  have la : ∀ {ρ c α}, (∀ i < t, (ρ i).length = r i) → (runs ρ c (k + 1) n ++ (arcs ρ α k ++ ρ k)).getLastD 0 = (ρ k).getLastD 0 := fun h => by
    rw [← List.append_assoc, last_app (ne h k (by omega))]
  refine ⟨glue (fun w => ∃ p q, p.length = r k ∧ w = q ++ p ∧ T (p ++ q)) (D k), cons_glue (cons_turn_n (r k) (fun w h => ?_) hT) hD, ring_glue ?_ hDr, ?_, ?_⟩
  · obtain ⟨ρ, c, α, g, rfl⟩ := hTf w h
    have := g.len k (by omega)
    simp [runs, this]
  · rintro w ⟨p, q, -, rfl, h⟩; exact ring_app (hTr _ h)
  · rintro w ⟨v, a, b, mid, β, rfl, ⟨p, q, h1, h2, h3⟩, h4⟩
    obtain ⟨ρ, c, α, g, e⟩ := hTf _ h3
    rw [runs, List.append_assoc] at e
    obtain ⟨rfl, rfl⟩ := List.append_inj e (by rw [h1, g.len k (by omega)])
    simp only [List.cons_append, List.cons.injEq] at h2
    obtain ⟨rfl, h2⟩ := h2
    rw [List.append_assoc] at h2
    have ea : a = (ρ k).getLastD 0 := by rw [← la (c := c) (α := α) g.len, ← h2, ← List.cons_append, last_app (by simp)]; rfl
    have eb : b = nxt ρ t k := by rw [← hd (c := c) (α := α) g.len, ← h2]; rfl
    refine ⟨ρ, c, fun i => if i = k then β else α i, ⟨g.len, g.cen, fun i hi => ?_⟩, ?_⟩
    · by_cases hik : i = k
      · subst hik
        simp only [sect, ite_true, ← ea, ← eb]
        exact ⟨by have := hDl _ h4; simp at this; omega, h4⟩
      · simp only [sect, hik, ite_false]; exact g.arc i (by omega)
    · rw [arcs, arcs_congr (α' := α) fun i hi => ite_eq_right (by omega)]
      simp only [ite_true]
      rw [show b :: (mid ++ a :: β) = b :: (mid ++ [a]) ++ β by simp, h2]; simp
  · have g := g₀
    obtain ⟨b, mid, a, h2⟩ := mid_split (M := runs ρ₀ c₀ (k + 1) n ++ (arcs ρ₀ α₀ k ++ ρ₀ k)) (by
      have h1 := g.len k (by omega)
      have h1' := hr k (by omega)
      cases n with
      | succ n => have := g.len (k + 1) (by omega); have := hr (k + 1) (by omega); simp [runs]; omega
      | zero =>
        cases k with
        | zero => have := h1t (by omega); simp [runs, arcs]; omega
        | succ k => have := g.len k (by omega); have := hr k (by omega); simp [runs, arcs]; omega)
    have ea : a = (ρ₀ k).getLastD 0 := by rw [← la (c := c₀) (α := α₀) g.len, h2, ← List.cons_append, last_app (by simp)]; rfl
    have eb : b = nxt ρ₀ t k := by rw [← hd (c := c₀) (α := α₀) g.len, h2]; rfl
    refine ⟨c₀ k, a, b, mid, α₀ k, ?_, ⟨ρ₀ k, c₀ k :: (runs ρ₀ c₀ (k + 1) n ++ arcs ρ₀ α₀ k), g.len k (by omega), ?_, ?_⟩, ?_⟩
    · rw [show b :: (mid ++ a :: α₀ k) = b :: (mid ++ [a]) ++ α₀ k by simp, ← h2, arcs]; simp
    · rw [← h2]; simp
    · convert hT0 using 1; rw [runs]; simp
    · rw [ea, eb]; exact (g.arc k (by omega)).2

/-- **Assembly.** Glue the sets `D i` into the gaps of the central set `Z`. -/
theorem assemble (hr : ∀ i < t, 1 ≤ r i) (h1t : t = 1 → 2 ≤ r 0) (hZ : Cons Z) (hZl : ∀ w, Z w → w.length = t + ∑ i ∈ Finset.range t, r i) (hZr : ∀ w, Z w → Ring w)
    (hD : ∀ i < t, Cons (D i)) (hDl : ∀ i < t, ∀ w, D i w → w.length = l i + 3) (hDr : ∀ i < t, ∀ w, D i w → Ring w) {ρ₀ c₀ α₀} (g₀ : Good r l Z D t t ρ₀ c₀ α₀) :
    ∃ T : List K → Prop, Cons T ∧ (∀ w, T w → Ring w ∧ ∃ ρ c α, Good r l Z D t t ρ c α ∧ w = arcs ρ α t) ∧ ∃ w, T w := by
  have main : ∀ k n, k + n = t → ∃ T : List K → Prop, Cons T ∧ (∀ w, T w → Ring w) ∧ (∀ w, T w → ∃ ρ c α, Good r l Z D t k ρ c α ∧ w = runs ρ c k n ++ arcs ρ α k) ∧
      T (runs ρ₀ c₀ k n ++ arcs ρ₀ α₀ k) := by
    intro k
    induction k with
    | zero =>
      rintro n rfl
      rw [Nat.zero_add] at *
      refine ⟨Z, hZ, hZr, fun w h => ?_, by simpa [arcs] using g₀.cen⟩
      obtain ⟨ρ, c, h1, h2⟩ := parse (r := r) n 0 w (by simpa using hZl w h)
      exact ⟨ρ, c, fun _ => [], ⟨fun i hi => h1 i (by omega) (by omega), h2 ▸ h, fun i hi => by omega⟩, by simpa [arcs] using h2⟩
    | succ k ih =>
      intro n h
      obtain ⟨T, h1, h2, h3, h4⟩ := ih (n + 1) (by omega)
      exact step hr h1t (by omega) (hD k (by omega)) (hDl k (by omega)) (hDr k (by omega)) g₀ h1 h2 h3 h4
  obtain ⟨T, h1, h2, h3, h4⟩ := main t 0 rfl
  exact ⟨T, h1, fun w h => ⟨h2 w h, by simpa [runs] using h3 w h⟩, _, h4⟩

end

end FCT.Fusion

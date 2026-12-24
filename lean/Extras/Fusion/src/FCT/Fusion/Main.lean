import FCT.Fusion.Assemble

/-! # Fusion without contraction -/

namespace FCT.Fusion

/-- The fourth color. -/
def z3 : K := (1, 1)

/-! ## Words for the sectors -/

set_option synthInstance.maxHeartbeats 400000 in
theorem next_col : ∀ a b : K, a ≠ z3 → b ≠ z3 → ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ z3 := by decide

/-- Paths between two different colors, in three colors. -/
theorem fill (n : ℕ) : ∀ a b : K, a ≠ z3 → b ≠ z3 → a ≠ b → ∃ α : List K, α.length = n ∧ z3 ∉ α ∧ (a :: (α ++ [b])).IsChain (· ≠ ·) := by
  induction n with
  | zero => intro a b _ _ h; exact ⟨[], rfl, by simp, by simpa using h⟩
  | succ n ih =>
    intro a b ha hb h
    obtain ⟨x, h1, h2, h3⟩ := next_col a b ha hb
    obtain ⟨α, l1, l2, l3⟩ := ih x b h3 hb h2
    exact ⟨x :: α, by simp [l1], by simp [l2, h3.symm], by rw [List.cons_append, List.isChain_cons_cons]; exact ⟨h1.symm, l3⟩⟩

theorem ring_sect {v a b : K} {α : List K} (hv : v ≠ a) (hv' : v ≠ b) (h : (a :: (α ++ [b])).IsChain (· ≠ ·)) : Ring (v :: a :: (α ++ [b])) := by
  show (v :: a :: (α ++ [b]) ++ [v]).IsChain (· ≠ ·)
  have : v :: a :: (α ++ [b]) ++ [v] = v :: ((a :: α) ++ b :: [v]) := by simp
  rw [this, List.cons_append, List.isChain_cons_cons, ← List.cons_append, List.isChain_split]
  exact ⟨hv, by simpa using h, by simpa using hv'.symm⟩

theorem perm3 {y a b y' a' b' : K} (h1 : y ≠ a) (h2 : y ≠ b) (h3 : a ≠ b) (h1' : y' ≠ a') (h2' : y' ≠ b') (h3' : a' ≠ b') :
    ∃ σ : Equiv.Perm K, σ y = y' ∧ σ a = a' ∧ σ b = b' := by
  let s1 := Equiv.swap y y'
  let s2 := Equiv.swap (s1 a) a'
  let s3 := Equiv.swap (s2 (s1 b)) b'
  have e1 : s1 y = y' := Equiv.swap_apply_left _ _
  have a1 : s1 a ≠ y' := fun h => h1 (s1.injective (by rw [e1, h]))
  have b1 : s1 b ≠ y' := fun h => h2 (s1.injective (by rw [e1, h]))
  have e2 : s2 (s1 a) = a' := Equiv.swap_apply_left _ _
  have y2 : s2 y' = y' := Equiv.swap_apply_of_ne_of_ne a1.symm h1'
  have b2 : s2 (s1 b) ≠ a' := fun h => h3 (s1.injective (s2.injective (by rw [e2, h])))
  have b3 : s2 (s1 b) ≠ y' := fun h => b1 (s2.injective (by rw [y2, h]))
  refine ⟨(s1.trans s2).trans s3, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · show s3 (s2 (s1 y)) = y'
    rw [e1, y2]; exact Equiv.swap_apply_of_ne_of_ne b3.symm h2'
  · show s3 (s2 (s1 a)) = a'
    rw [e2]; exact Equiv.swap_apply_of_ne_of_ne b2.symm h3'

theorem perm2 {y a y' a' : K} (h1 : y ≠ a) (h1' : y' ≠ a') : ∃ σ : Equiv.Perm K, σ y = y' ∧ σ a = a' := by
  have : ∀ x y : K, ∃ z, x ≠ z ∧ y ≠ z := by decide
  obtain ⟨b, h2, h3⟩ := this y a
  obtain ⟨b', h2', h3'⟩ := this y' a'
  obtain ⟨σ, e1, e2, -⟩ := perm3 h1 h2 h3 h1' h2' h3'
  exact ⟨σ, e1, e2⟩

/-- If both neighbors of `v` always have the same color, then `v` is free to change. -/
theorem free {D : List K → Prop} (hD : Cons D) (heq : ∀ v a b α, D (v :: a :: (α ++ [b])) → a = b) {v a : K} {α : List K} (h : D (v :: a :: (α ++ [a])))
    (hr : v ≠ a) {x : K} (hx : x ≠ a) : D (x :: a :: (α ++ [a])) := by
  rcases eq_or_ne x v with rfl | hxv
  · exact h
  obtain ⟨c, hc, rfl, hna⟩ : ∃ c, c ≠ 0 ∧ x = v + c ∧ ¬ same c v a := by
    have : ∀ x v a : K, x ≠ v → v ≠ a → x ≠ a → ∃ c, c ≠ 0 ∧ x = v + c ∧ ¬ same c v a := by decide
    exact this x v a hxv hr hx
  obtain ⟨r, A, f⟩ := hD _ h c hc
  have len : (v :: a :: (α ++ [a])).length = α.length + 3 := by simp
  rw [len] at A f
  have v0 : (v :: a :: (α ++ [a])).getD 0 0 = v := rfl
  have v1 : (v :: a :: (α ++ [a])).getD 1 0 = a := rfl
  have vl : (v :: a :: (α ++ [a])).getD (α.length + 2) 0 = a := by simp [List.getD_eq_getElem?_getD]
  -- the two neighbors are in one chain
  have rab : r 1 (α.length + 2) := by
    by_contra hn
    classical
    have := f (fun i => decide (r 1 i)) fun i j _ _ hij => by simp only [decide_eq_decide]; exact ⟨fun h => A.trans h hij, fun h => A.trans h (A.symm hij)⟩
    have r11 := A.refl 1
    have e : sw c (fun i => decide (r 1 i)) (v :: a :: (α ++ [a])) = (if r 1 0 then v + c else v) :: (a + c) :: ((α.mapIdx fun i x => if r 1 (i + 1 + 1) then x + c else x) ++ [a]) := by
      simp [sw, List.mapIdx_cons, List.mapIdx_append, r11, hn]
    rw [e] at this
    have := heq _ _ _ _ this
    exact hc (by simpa using this)
  -- so `v` is alone
  have al : ∀ i < α.length + 3, r 0 i → i = 0 := by
    intro i hi h0
    by_contra hi0
    have : r 0 1 := by
      by_cases i1 : i = 1
      · exact i1 ▸ h0
      · exact A.nc (a := 0) (b := 1) (c := i) (d := α.length + 2) (by omega) (by omega) (by omega) (by omega) h0 rab
    exact hna (A.ty (by omega) (by omega) this)
  have := f (fun i => decide (i = 0)) fun i j hi hj hij => by
    simp only [decide_eq_decide]
    exact ⟨fun h => al j hj (h ▸ hij), fun h => al i hi (h ▸ A.symm hij)⟩
  convert this using 1
  simp only [sw, List.mapIdx_cons, List.mapIdx_append]
  simp only [decide_true, ite_true, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false, Bool.false_eq_true, ite_false, List.mapIdx_nil, List.cons.injEq, true_and]
  congr 1
  exact (List.ext_getElem (by simp) (by simp))

/-! ## The central ring -/

theorem ring_runs {ρ : ℕ → List K} {t : ℕ} (ht : 1 ≤ t) (ne : ∀ i < t, ρ i ≠ []) (h3 : ∀ i < t, z3 ∉ ρ i) (hc : ∀ i < t, (ρ i).IsChain (· ≠ ·)) :
    Ring (runs ρ (fun _ => z3) 0 t) := by
  have key : ∀ n k, k + n = t → ∀ z, z ≠ z3 → (z3 :: (runs ρ (fun _ => z3) k n ++ [z])).IsChain (· ≠ ·) := by
    intro n
    induction n with
    | zero => intro k _ z hz; simpa [runs] using hz.symm
    | succ n ih =>
      intro k hk z hz
      have h := ih (k + 1) (by omega) z hz
      have e : z3 :: (runs ρ (fun _ => z3) k (n + 1) ++ [z]) = (z3 :: ρ k) ++ z3 :: (runs ρ (fun _ => z3) (k + 1) n ++ [z]) := by simp [runs]
      rw [e, List.isChain_split]
      refine ⟨?_, h⟩
      have hk3 := h3 k (by omega)
      have hkc := hc k (by omega)
      rw [List.cons_append, List.isChain_cons, List.isChain_append]
      refine ⟨fun y hy => ?_, hkc, by simp, fun x hx y hy => ?_⟩
      · rintro rfl
        have := List.mem_of_mem_head? hy
        rw [List.head?_append] at hy
        cases e : ρ k with
        | nil => exact ne k (by omega) e
        | cons x u => rw [e] at hy hk3; simp at hy; simp [hy] at hk3
      · simp at hy; subst hy; rintro rfl; exact hk3 (List.mem_of_mem_getLast? hx)
  cases e : ρ 0 with
  | nil => exact absurd e (ne 0 (by omega))
  | cons x u =>
    have hx : x ≠ z3 := fun h => h3 0 (by omega) (by rw [e, h]; simp)
    have := (key t 0 (by omega) x hx).tail
    obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    unfold Ring
    rw [runs, e] at this ⊢
    simpa using this

theorem mem_runs {ρ : ℕ → List K} {c : ℕ → K} {x : K} : ∀ {n k : ℕ}, x ∈ runs ρ c k n ↔ ∃ i, k ≤ i ∧ i < k + n ∧ (x ∈ ρ i ∨ x = c i) := by
  intro n
  induction n with
  | zero => intro k; simp [runs]; intro i h1 h2; omega
  | succ n ih =>
    intro k
    rw [runs, List.mem_append, List.mem_cons, ih]
    constructor
    · rintro (h | h | ⟨i, h1, h2, h⟩)
      · exact ⟨k, le_rfl, by omega, .inl h⟩
      · exact ⟨k, le_rfl, by omega, .inr h⟩
      · exact ⟨i, by omega, by omega, h⟩
    · rintro ⟨i, h1, h2, h⟩
      rcases eq_or_ne i k with rfl | h3
      · tauto
      · exact .inr (.inr ⟨i, by omega, by omega, h⟩)

theorem arcs_len {ρ α : ℕ → List K} {r l : ℕ → ℕ} : ∀ {t : ℕ}, (∀ i < t, (ρ i).length = r i) → (∀ i < t, (α i).length = l i) → (arcs ρ α t).length = ∑ i ∈ Finset.range t, (r i + l i) := by
  intro t
  induction t with
  | zero => intros; rfl
  | succ t ih =>
    intro h1 h2
    rw [arcs, List.length_append, List.length_append, ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)), h1 t (by omega), h2 t (by omega), Finset.sum_range_succ]; omega

/-! ## Runs read off a coloring of the neighbors of `v` -/

section
variable {r : ℕ → ℕ} {t : ℕ}

def St (r : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, r j
theorem St_succ (i : ℕ) : St r (i + 1) = St r i + r i := Finset.sum_range_succ _ _
theorem St_mono {i j : ℕ} (h : i ≤ j) : St r i ≤ St r j := Finset.sum_le_sum_of_subset (Finset.range_mono h)
theorem St_cover : ∀ {t p : ℕ}, p < St r t → ∃ i < t, ∃ j < r i, p = St r i + j := by
  intro t
  induction t with
  | zero => intro p h; simp [St] at h
  | succ t ih =>
    intro p h
    rcases Nat.lt_or_ge p (St r t) with h1 | h1
    · obtain ⟨i, hi, h⟩ := ih h1; exact ⟨i, by omega, h⟩
    · rw [St_succ] at h; exact ⟨t, by omega, p - St r t, by omega, by omega⟩

def rho (r : ℕ → ℕ) (col : ℕ → K) (i : ℕ) : List K := (List.range (r i)).map fun j => col (St r i + j)

theorem rho_len (col : ℕ → K) (i : ℕ) : (rho r col i).length = r i := by simp [rho]
theorem rho_mem {col : ℕ → K} {i : ℕ} {x : K} : x ∈ rho r col i ↔ ∃ j < r i, col (St r i + j) = x := by simp [rho]
theorem rho_ne {col : ℕ → K} {i : ℕ} (h : 1 ≤ r i) : rho r col i ≠ [] := fun e => by
  have := rho_len (r := r) col i; rw [e] at this; simp at this; omega
theorem rho_head {col : ℕ → K} {i : ℕ} (h : 1 ≤ r i) : (rho r col i).headD 0 = col (St r i) := by
  unfold rho; obtain ⟨n, hn⟩ : ∃ n, r i = n + 1 := ⟨r i - 1, by omega⟩
  rw [hn, List.range_succ_eq_map]; simp
theorem rho_last {col : ℕ → K} {i : ℕ} (h : 1 ≤ r i) : (rho r col i).getLastD 0 = col (St r (i + 1) - 1) := by
  obtain ⟨n, hn⟩ : ∃ n, r i = n + 1 := ⟨r i - 1, by omega⟩
  rw [St_succ]; unfold rho
  rw [hn, List.range_succ, List.map_append, last_app (by simp)]; simp
theorem rho_chain {col : ℕ → K} {i : ℕ} (h : ∀ j, j + 1 < r i → col (St r i + j) ≠ col (St r i + j + 1)) : (rho r col i).IsChain (· ≠ ·) := by
  rw [List.isChain_iff_getElem]
  intro j hj
  rw [rho_len] at hj
  simpa [rho, Nat.add_assoc] using h j hj

theorem last_mem {u : List K} (h : u ≠ []) : u.getLastD 0 ∈ u := by
  rcases List.eq_nil_or_concat u with rfl | ⟨u, x, rfl⟩
  · exact absurd rfl h
  · simp

end

theorem ring_map (σ : Equiv.Perm K) {w : List K} (h : Ring (w.map σ)) : Ring w := by
  cases w with
  | nil => simp [Ring]
  | cons x u =>
    have h : ((x :: u ++ [x]).map σ).IsChain (· ≠ ·) := by simpa [Ring] using h
    rw [List.isChain_map] at h
    exact h.imp fun a b h e => h (by rw [e])

/-! ## The theorem -/

/-- **Fusion without contraction.** A vertex `v` inside a configuration has the ring vertices `ρ 0, …, ρ (t-1)` (runs of lengths `r i ≥ 1`) as neighbors; between two runs the ring goes on
with an arc of `l i` vertices, cut off by a sector whose ring is `v`, the last vertex before the arc, the arc, and the first vertex after it.
If the configuration is D-reducible, `v` has at least three neighbors on the ring, and `v` has degree at least 5 when each sector counts as one more neighbor, then some sector is D-reducible.
`E i` says which ring colorings extend into sector `i`; `hext` says that a coloring that extends gives `v` a color. -/
theorem fusion {t : ℕ} {r l : ℕ → ℕ} {Ext : List K → Prop} {E : ℕ → List K → Prop} (hr : ∀ i < t, 1 ≤ r i) (hW : 3 ≤ ∑ i ∈ Finset.range t, r i) (hN : 5 ≤ t + ∑ i ∈ Finset.range t, r i)
    (hE : ∀ i < t, ∀ (σ : Equiv.Perm K) w, E i w → E i (w.map σ))
    (hext : ∀ ρ α : ℕ → List K, (∀ i < t, (ρ i).length = r i) → (∀ i < t, (α i).length = l i) → Ring (arcs ρ α t) → Ext (arcs ρ α t) →
      ∃ x, (∀ i < t, x ∉ ρ i) ∧ ∀ i < t, E i (sect ρ (fun _ => x) α t i))
    (hK : DRed (∑ i ∈ Finset.range t, (r i + l i)) Ext) : ∃ i < t, DRed (l i + 3) (E i) := by
  by_contra hcon
  have t1 : 1 ≤ t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · simp at hW
    · exact h
  have h1t : t = 1 → 2 ≤ r 0 := by rintro rfl; simp at hW; omega
  -- the leftover sets, closed under renaming colors
  have ex : ∀ i, ∃ D : List K → Prop, i < t → Cons D ∧ (∀ w, D w → w.length = l i + 3 ∧ Ring w) ∧ (∃ w, D w) ∧ (∀ w, D w → ¬ E i w) ∧ ∀ (σ : Equiv.Perm K) w, D w → D (w.map σ) := by
    intro i
    by_cases hi : i < t
    · have : ¬ DRed (l i + 3) (E i) := fun h => hcon ⟨i, hi, h⟩
      unfold DRed at this
      push Not at this
      obtain ⟨D, h1, h2, ⟨w, h3⟩, h4⟩ := this
      refine ⟨fun w => ∃ σ : Equiv.Perm K, D (w.map σ), fun _ => ⟨cons_perm h1, ?_, ⟨w, 1, by simpa using h3⟩, ?_, ?_⟩⟩
      · rintro w ⟨σ, h⟩
        have := h2 _ h
        refine ⟨by simpa using this.1, ?_⟩
        exact ring_map σ this.2
      · rintro w ⟨σ, h⟩ h'; exact h4 _ h (hE i hi σ w h')
      · rintro σ w ⟨τ, h⟩
        refine ⟨σ⁻¹.trans τ, ?_⟩
        convert h using 1
        rw [List.map_map]; congr 1; funext x; simp
    · exact ⟨fun _ => False, fun h => absurd h hi⟩
  choose D hD using ex
  have hDc := fun i hi => (hD i hi).1
  have hDl := fun i hi w h => ((hD i hi).2.1 w h).1
  have hDr := fun i hi w h => ((hD i hi).2.1 w h).2
  have hDn := fun i hi => (hD i hi).2.2.1
  have hDE := fun i hi => (hD i hi).2.2.2.1
  have hDp := fun i hi => (hD i hi).2.2.2.2
  have form : ∀ i < t, ∃ v a b α, D i (v :: a :: (α ++ [b])) ∧ α.length = l i := by
    intro i hi
    obtain ⟨w, h⟩ := hDn i hi
    have hl := hDl i hi w h
    rcases w with _ | ⟨v, _ | ⟨a, w⟩⟩
    · simp at hl
    · simp at hl
    rcases List.eq_nil_or_concat w with rfl | ⟨α, b, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append] at h hl
      exact ⟨v, a, b, α, h, by simpa using hl⟩
  have sect_ne : ∀ {v a b : K} {α : List K}, Ring (v :: a :: (α ++ [b])) → v ≠ a ∧ v ≠ b := by
    intro v a b α h
    have h : (v :: a :: (α ++ [b]) ++ [v]).IsChain (· ≠ ·) := h
    have e : v :: a :: (α ++ [b]) ++ [v] = (v :: a :: α) ++ b :: [v] := by simp
    refine ⟨((List.isChain_cons_cons.1 h).1), ?_⟩
    rw [e, List.isChain_split] at h
    exact fun e => (List.isChain_cons_cons.1 h.2).1 e.symm
  have Wt : ∑ i ∈ Finset.range t, r i = St r t := rfl
  have nx : ∀ (col : ℕ → K) i, i < t → nxt (rho r col) t i = col (if i + 1 < t then St r (i + 1) else 0) := fun col i hi => by
    unfold nxt
    split_ifs with h
    · exact rho_head (hr _ h)
    · exact rho_head (hr _ (by omega))
  by_cases hc : ∃ j < t, ∀ v a b α, D j (v :: a :: (α ++ [b])) → a = b
  · obtain ⟨j, hj, heq⟩ := hc
    obtain ⟨s, hs⟩ : ∃ s, s = St r (j + 1) := ⟨_, rfl⟩
    have s1 : 1 ≤ s := by rw [hs, St_succ]; have := hr j hj; omega
    have s2 : s ≤ St r t := hs ▸ St_mono (by omega)
    let q : ℕ → ℕ := fun p => if s ≤ p then p - s else p + St r t - s
    let col : ℕ → K := fun p => if q p = 0 ∨ q p + 1 = St r t then 0 else if q p % 2 = 1 then (1, 0) else (0, 1)
    have col3 : ∀ p, col p ≠ z3 := fun p => by simp only [col]; split_ifs <;> decide
    have colne : ∀ p p', p < St r t → (p' = p + 1 ∧ p' < St r t ∨ p + 1 = St r t ∧ p' = 0) → p + 1 ≠ s → col p ≠ col p' := by
      intro p p' hp h hps
      have : q p' = q p + 1 ∧ q p' < St r t := by simp only [q]; split_ifs <;> omega
      simp only [col]
      rw [this.1]
      by_cases a1 : q p = 0
      · rw [ite_eq_left (.inl a1), ite_eq_right (by omega), ite_eq_left (by omega)]; decide
      by_cases a2 : q p + 1 + 1 = St r t
      · rw [ite_eq_right (by omega), ite_eq_left (show q p + 1 = 0 ∨ q p + 1 + 1 = St r t from .inr a2)]; split_ifs <;> decide
      rw [ite_eq_right (show ¬ (q p = 0 ∨ q p + 1 = St r t) by omega), ite_eq_right (show ¬ (q p + 1 = 0 ∨ q p + 1 + 1 = St r t) by omega)]
      by_cases a3 : q p % 2 = 1
      · rw [ite_eq_left a3, ite_eq_right (by omega)]; decide
      · rw [ite_eq_right a3, ite_eq_left (by omega)]; decide
    have inner : ∀ i < t, ∀ k, k + 1 < r i → St r i + k + 1 < St r t ∧ St r i + k + 1 ≠ s := by
      intro i hi k hk
      have a := St_succ (r := r) i
      have b := St_mono (r := r) (show i + 1 ≤ t by omega)
      refine ⟨by omega, fun e => ?_⟩
      rcases Nat.lt_or_ge j i with h | h
      · have := St_mono (r := r) (show j + 1 ≤ i by omega); omega
      · have := St_mono (r := r) (show i + 1 ≤ j + 1 by omega); omega
    have gap_ne : ∀ i < t, i ≠ j → col (St r (i + 1) - 1) ≠ col (if i + 1 < t then St r (i + 1) else 0) := by
      intro i hi hij
      have a := St_succ (r := r) i
      have a' := hr i hi
      have b := St_mono (r := r) (show i + 1 ≤ t by omega)
      refine colne _ _ (by omega) ?_ ?_
      · split_ifs with h
        · have c := St_succ (r := r) (i + 1)
          have := hr _ h
          have := St_mono (r := r) (show i + 1 + 1 ≤ t by omega)
          exact .inl (by omega)
        · obtain rfl : t = i + 1 := by omega
          exact .inr (by omega)
      · have c := St_succ (r := r) j
        have := hr j hj
        rcases Nat.lt_or_ge i j with h | h
        · have := St_mono (r := r) (show i + 1 ≤ j by omega); omega
        · have := St_mono (r := r) (show j + 1 ≤ i by omega); omega
    have gj : col (St r (j + 1) - 1) = 0 ∧ col (if j + 1 < t then St r (j + 1) else 0) = 0 := by
      rw [← hs]
      have e1 : q (s - 1) + 1 = St r t := by simp only [q]; split_ifs <;> omega
      have e2 : q (if j + 1 < t then s else 0) = 0 := by
        split_ifs with h
        · simp only [q]; split_ifs <;> omega
        · have : s = St r t := by rw [hs]; congr 1; omega
          simp only [q]; split_ifs <;> omega
      exact ⟨by simp only [col]; exact ite_eq_left (.inr e1), by simp only [col]; exact ite_eq_left (.inl e2)⟩
    let D' : ℕ → List K → Prop := fun i => if i = j then D j else fun w => w.length = l i + 3 ∧ Ring w
    have arcs0 : ∀ i, ∃ α : List K, i < t → α.length = l i ∧ D' i (z3 :: col (St r (i + 1) - 1) :: (α ++ [col (if i + 1 < t then St r (i + 1) else 0)])) := by
      intro i
      by_cases hi : i < t
      · by_cases hij : i = j
        · subst hij
          obtain ⟨v, a, b, α, h, hα⟩ := form i hi
          obtain rfl := heq _ _ _ _ h
          obtain ⟨σ, e1, e2⟩ := perm2 (sect_ne (hDr i hi _ h)).1 (show z3 ≠ 0 by decide)
          refine ⟨α.map σ, fun _ => ⟨by simpa using hα, ?_⟩⟩
          simp only [D', ite_true]
          rw [gj.1, gj.2]
          simpa [e1, e2] using hDp i hi σ _ h
        · obtain ⟨α, h1, h2, h3⟩ := fill (l i) _ _ (col3 _) (col3 _) (gap_ne i hi hij)
          refine ⟨α, fun _ => ⟨h1, ?_⟩⟩
          simp only [D', hij, ite_false]
          exact ⟨by simp [h1], ring_sect (col3 _).symm (col3 _).symm h3⟩
      · exact ⟨[], fun h => absurd h hi⟩
    choose α₀ hα₀ using arcs0
    have g₀ : Good r l (fun w => w.length = t + St r t ∧ Ring w) D' t t (rho r col) (fun _ => z3) α₀ := by
      refine ⟨fun i _ => rho_len _ _, ⟨?_, ?_⟩, fun i hi => ⟨(hα₀ i hi).1, ?_⟩⟩
      · rw [runs_len (r := r) fun i _ _ => rho_len _ _]; simp [St]
      · refine ring_runs t1 (fun i hi => rho_ne (hr i hi)) (fun i hi h => ?_) fun i hi => rho_chain fun k hk => ?_
        · obtain ⟨k, -, h⟩ := rho_mem.1 h; exact col3 _ h
        · have := inner i hi k hk
          exact colne _ _ (by omega) (.inl ⟨rfl, this.1⟩) this.2
      · unfold sect; rw [rho_last (hr i hi), nx col i hi]; exact (hα₀ i hi).2
    obtain ⟨T, h1, h2, h3⟩ := assemble (Z := fun w => w.length = t + St r t ∧ Ring w) (D := D') hr h1t (cons_full _) (fun w h => h.1) (fun w h => h.2)
      (fun i hi => by simp only [D']; split_ifs; exacts [hDc j hj, cons_full _])
      (fun i hi w h => by simp only [D'] at h; split_ifs at h with e; exacts [e ▸ hDl j hj w h, h.1])
      (fun i hi w h => by simp only [D'] at h; split_ifs at h with e; exacts [hDr j hj w h, h.2]) g₀
    obtain ⟨w, h4, h5⟩ := hK T h1 (fun w h => by obtain ⟨a, ρ, c, α, g, rfl⟩ := h2 w h; exact ⟨arcs_len g.len fun i hi => (g.arc i hi).1, a⟩) h3
    obtain ⟨a, ρ, c, α, g, rfl⟩ := h2 w h4
    obtain ⟨x, h6, h7⟩ := hext ρ α g.len (fun i hi => (g.arc i hi).1) a h5
    have dj := (g.arc j hj).2
    simp only [D', ite_true] at dj
    have ejr := heq _ _ _ _ dj
    refine hDE j hj _ ?_ (h7 j hj)
    have nj : ρ j ≠ [] := fun e => by have := g.len j hj; have := hr j hj; rw [e] at *; simp at *; omega
    unfold sect at dj ⊢
    rw [← ejr] at dj ⊢
    exact free (hDc j hj) heq dj (sect_ne (hDr j hj _ dj)).1 fun e => h6 j hj (by rw [show x = (ρ j).getLastD 0 from e]; exact last_mem nj)
  · push Not at hc
    let col : ℕ → K := fun p => if p + 1 = St r t then (0, 1) else if p % 2 = 0 then 0 else (1, 0)
    have col3 : ∀ p, col p ≠ z3 := fun p => by simp only [col]; split_ifs <;> decide
    have colne : ∀ p p', p < St r t → (p' = p + 1 ∧ p' < St r t ∨ p + 1 = St r t ∧ p' = 0) → col p ≠ col p' := by
      rintro p p' hp (⟨rfl, h⟩ | ⟨h, rfl⟩)
      · simp only [col]
        rw [ite_eq_right (by omega)]
        by_cases a2 : p + 1 + 1 = St r t
        · rw [ite_eq_left a2]; split_ifs <;> decide
        rw [ite_eq_right a2]
        by_cases a3 : p % 2 = 0
        · rw [ite_eq_left a3, ite_eq_right (by omega)]; decide
        · rw [ite_eq_right a3, ite_eq_left (by omega)]; decide
      · simp only [col]
        rw [ite_eq_left h, ite_eq_right (show ¬ 0 + 1 = St r t by omega)]; decide
    have gap_ne : ∀ i < t, col (St r (i + 1) - 1) ≠ col (if i + 1 < t then St r (i + 1) else 0) := by
      intro i hi
      have a := St_succ (r := r) i
      have a' := hr i hi
      have b := St_mono (r := r) (show i + 1 ≤ t by omega)
      refine colne _ _ (by omega) ?_
      split_ifs with h
      · have c := St_succ (r := r) (i + 1)
        have := hr _ h
        have := St_mono (r := r) (show i + 1 + 1 ≤ t by omega)
        exact .inl (by omega)
      · obtain rfl : t = i + 1 := by omega
        exact .inr (by omega)
    have arcs0 : ∀ i, ∃ α : List K, i < t → α.length = l i ∧ D i (z3 :: col (St r (i + 1) - 1) :: (α ++ [col (if i + 1 < t then St r (i + 1) else 0)])) := by
      intro i
      by_cases hi : i < t
      · obtain ⟨v, a, b, α, h, hab⟩ := hc i hi
        have n := sect_ne (hDr i hi _ h)
        obtain ⟨σ, e1, e2, e3⟩ := perm3 n.1 n.2 hab (col3 _).symm (col3 _).symm (gap_ne i hi)
        refine ⟨α.map σ, fun _ => ⟨by simpa using hDl i hi _ h, ?_⟩⟩
        simpa only [List.map_cons, List.map_append, List.map_nil, e1, e2, e3] using hDp i hi σ _ h
      · exact ⟨[], fun h => absurd h hi⟩
    choose α₀ hα₀ using arcs0
    have occ : ∀ p < St r t, col p ∈ runs (rho r col) (fun _ => z3) 0 t := fun p hp => by
      obtain ⟨i, hi, k, hk, rfl⟩ := St_cover hp
      exact mem_runs.2 ⟨i, by omega, by omega, .inl (rho_mem.2 ⟨k, hk, rfl⟩)⟩
    have g₀ : Good r l (fun w => w.length = t + St r t ∧ Ring w ∧ ∀ z, z ∈ w) D t t (rho r col) (fun _ => z3) α₀ := by
      refine ⟨fun i _ => rho_len _ _, ⟨?_, ?_, ?_⟩, fun i hi => ⟨(hα₀ i hi).1, ?_⟩⟩
      · rw [runs_len (r := r) fun i _ _ => rho_len _ _]; simp [St]
      · refine ring_runs t1 (fun i hi => rho_ne (hr i hi)) (fun i hi h => ?_) fun i hi => rho_chain fun k hk => ?_
        · obtain ⟨k, -, h⟩ := rho_mem.1 h; exact col3 _ h
        · have a := St_succ (r := r) i
          have b := St_mono (r := r) (show i + 1 ≤ t by omega)
          exact colne _ _ (by omega) (.inl ⟨rfl, by omega⟩)
      · intro z
        have c0 : col 0 = 0 := by simp only [col]; rw [ite_eq_right (by omega)]; rfl
        have c1 : col 1 = (1, 0) := by simp only [col]; rw [ite_eq_right (by omega)]; rfl
        have c2 : col (St r t - 1) = (0, 1) := by simp only [col]; rw [ite_eq_left (by omega)]
        have h0 := occ 0 (by omega)
        have h1 := occ 1 (by omega)
        have h2 := occ (St r t - 1) (by omega)
        rw [c0] at h0; rw [c1] at h1; rw [c2] at h2
        have h3 : z3 ∈ runs (rho r col) (fun _ => z3) 0 t := mem_runs.2 ⟨0, by omega, by omega, .inr rfl⟩
        have : z = 0 ∨ z = (1, 0) ∨ z = (0, 1) ∨ z = z3 := by revert z; decide
        rcases this with rfl | rfl | rfl | rfl <;> assumption
      · unfold sect; rw [rho_last (hr i hi), nx col i hi]; exact (hα₀ i hi).2
    obtain ⟨T, h1, h2, h3⟩ := assemble (Z := fun w => w.length = t + St r t ∧ Ring w ∧ ∀ z, z ∈ w) (D := D) hr h1t (cons_four (by omega)) (fun w h => h.1) (fun w h => h.2.1)
      hDc hDl hDr g₀
    obtain ⟨w, h4, h5⟩ := hK T h1 (fun w h => by obtain ⟨a, ρ, c, α, g, rfl⟩ := h2 w h; exact ⟨arcs_len g.len fun i hi => (g.arc i hi).1, a⟩) h3
    obtain ⟨a, ρ, c, α, g, rfl⟩ := h2 w h4
    obtain ⟨x, h6, h7⟩ := hext ρ α g.len (fun i hi => (g.arc i hi).1) a h5
    obtain ⟨i, -, hi, h⟩ := mem_runs.1 (g.cen.2.2 x)
    have hi : i < t := by omega
    rcases h with h | rfl
    · exact h6 i hi h
    · exact hDE i hi _ (g.arc i hi).2 (h7 i hi)

/-! ## The same with the extendable colorings spelled out -/

/-- The ring colorings that extend into the configuration put together from a vertex `v` and its sectors: some color of `v` differs from its ring neighbors and suits every sector. -/
def Fused (t : ℕ) (r l : ℕ → ℕ) (E : ℕ → List K → Prop) (w : List K) : Prop :=
  ∃ ρ α : ℕ → List K, (∀ i < t, (ρ i).length = r i) ∧ (∀ i < t, (α i).length = l i) ∧ w = arcs ρ α t ∧
    ∃ x, (∀ i < t, x ∉ ρ i) ∧ ∀ i < t, E i (sect ρ (fun _ => x) α t i)

theorem arcs_inj {ρ α ρ' α' : ℕ → List K} {r l : ℕ → ℕ} : ∀ {t : ℕ}, (∀ i < t, (ρ i).length = r i) → (∀ i < t, (α i).length = l i) → (∀ i < t, (ρ' i).length = r i) →
    (∀ i < t, (α' i).length = l i) → arcs ρ α t = arcs ρ' α' t → ∀ i < t, ρ i = ρ' i ∧ α i = α' i := by
  intro t
  induction t with
  | zero => intros; omega
  | succ t ih =>
    intro h1 h2 h3 h4 e i hi
    rw [arcs, arcs] at e
    obtain ⟨e1, e2⟩ := List.append_inj' e (by rw [h2 t (by omega), h4 t (by omega)])
    obtain ⟨e3, e4⟩ := List.append_inj' e1 (by rw [h1 t (by omega), h3 t (by omega)])
    rcases Nat.lt_or_ge i t with h | h
    · exact ih (fun i hi => h1 i (by omega)) (fun i hi => h2 i (by omega)) (fun i hi => h3 i (by omega)) (fun i hi => h4 i (by omega)) e3 i h
    · obtain rfl : i = t := by omega
      exact ⟨e4, e2⟩

/-- **Fusion without contraction**, contrapositive: sectors that are not D-reducible give a configuration that is not D-reducible. -/
theorem fused {t : ℕ} {r l : ℕ → ℕ} {E : ℕ → List K → Prop} (hr : ∀ i < t, 1 ≤ r i) (hW : 3 ≤ ∑ i ∈ Finset.range t, r i) (hN : 5 ≤ t + ∑ i ∈ Finset.range t, r i)
    (hE : ∀ i < t, ∀ (σ : Equiv.Perm K) w, E i w → E i (w.map σ)) (hS : ∀ i < t, ¬ DRed (l i + 3) (E i)) :
    ¬ DRed (∑ i ∈ Finset.range t, (r i + l i)) (Fused t r l E) := fun hK => by
  have ext : ∀ ρ α : ℕ → List K, (∀ i < t, (ρ i).length = r i) → (∀ i < t, (α i).length = l i) → Ring (arcs ρ α t) → Fused t r l E (arcs ρ α t) →
      ∃ x, (∀ i < t, x ∉ ρ i) ∧ ∀ i < t, E i (sect ρ (fun _ => x) α t i) := by
    rintro ρ α h1 h2 - ⟨ρ', α', h3, h4, e, x, h5, h6⟩
    have q := arcs_inj h1 h2 h3 h4 e
    refine ⟨x, fun i hi => (q i hi).1 ▸ h5 i hi, fun i hi => ?_⟩
    have := h6 i hi
    unfold sect nxt at this ⊢
    rwa [(q i hi).1, (q i hi).2, (q (if i + 1 < t then i + 1 else 0) (by split_ifs <;> omega)).1]
  obtain ⟨i, hi, h⟩ := fusion hr hW hN hE ext hK
  exact hS i hi h

end FCT.Fusion

import FCT.Fusion.Word

/-! # Two consistent sets: all ring colorings, and those with all four colors -/

namespace FCT.Fusion

/-! ## Chains given by labels -/

theorem nc_lab {n : ℕ} (f : ℕ → ℕ) (h : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → d < n → f a = f c → f b = f d → f a = f b) : NC n fun i j => f i = f j :=
  ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h', fun {a b c d} h1 h2 h3 h4 => h a b c d h1 h2 h3 h4⟩

section gap
variable (n : ℕ) (A : ℕ → Prop) [DecidablePred A]

def cnt (i : ℕ) : ℕ := ((Finset.range i).filter A).card

/-- The vertices in `A` form one chain, the others one chain for each gap. -/
def lab (i : ℕ) : ℕ := if A i then n + 1 else if cnt A i = cnt A n then 0 else cnt A i

variable {n A}
theorem cnt_mono {i j : ℕ} (h : i ≤ j) : cnt A i ≤ cnt A j :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))
theorem cnt_le (i : ℕ) : cnt A i ≤ i := by
  have := Finset.card_filter_le (Finset.range i) A; rwa [Finset.card_range] at this
theorem cnt_succ (i : ℕ) : cnt A (i + 1) = cnt A i + if A i then 1 else 0 := by
  unfold cnt; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem gap_nc : NC n fun i j => lab n A i = lab n A j := by
  refine nc_lab _ fun a b c d h1 h2 h3 h4 h h' => ?_
  have m1 := cnt_mono (A := A) h1
  have m2 := cnt_mono (A := A) h2
  have m3 := cnt_mono (A := A) h3
  have m4 := cnt_mono (A := A) (show d ≤ n by omega)
  have ln := cnt_le (A := A) n
  have st : ∀ x y, A x → x < y → cnt A x + 1 ≤ cnt A y := fun x y hx hy => by
    have := cnt_mono (A := A) (show x + 1 ≤ y from hy); rw [cnt_succ, ite_eq_left hx] at this; exact this
  have q1 : A a → ¬ A b → cnt A a + 1 ≤ cnt A b := fun h h' => st a b h (lt_of_le_of_ne h1 fun e => h' (e ▸ h))
  have q2 : A b → ¬ A c → cnt A b + 1 ≤ cnt A c := fun h h' => st b c h (lt_of_le_of_ne h2 fun e => h' (e ▸ h))
  have q3 : A c → ¬ A d → cnt A c + 1 ≤ cnt A d := fun h h' => st c d h (lt_of_le_of_ne h3 fun e => h' (e ▸ h))
  have q4 : A d → cnt A d + 1 ≤ cnt A n := fun h => st d n h h4
  unfold lab at *
  by_cases ha : A a <;> by_cases hb : A b <;> by_cases hc : A c <;> by_cases hd : A d <;>
    simp only [ha, hb, hc, hd, ite_true, ite_false, not_true, not_false_iff, true_implies, false_implies] at h h' q1 q2 q3 q4 ⊢ <;>
    (split_ifs at h h' ⊢ <;> omega)

end gap

theorem same_other : ∀ c e x y : K, c ≠ 0 → ¬ same c e x → ¬ same c e y → same c x y := by decide

/-- The colors of the pair of `e` form one chain. -/
theorem gap_adm {c : K} (hc : c ≠ 0) (e : K) (n : ℕ) (κ : ℕ → K) : Adm c n κ fun i j => lab n (fun i => same c e (κ i)) i = lab n (fun i => same c e (κ i)) j := by
  have ln := cnt_le (A := fun i => same c e (κ i)) n
  refine { gap_nc with ty := ?_, adj := ?_, clo := ?_ }
  · intro i j hi hj h
    have hi' := cnt_mono (A := fun i => same c e (κ i)) hi.le
    have hj' := cnt_mono (A := fun i => same c e (κ i)) hj.le
    unfold lab at h
    by_cases h1 : same c e (κ i) <;> by_cases h2 : same c e (κ j) <;> simp only [h1, h2, ite_true, ite_false] at h
    · exact same_trans (same_symm h1) h2
    · split_ifs at h; omega
    · split_ifs at h; omega
    · exact same_other c e _ _ hc h1 h2
  · intro i hi h
    unfold lab
    by_cases h1 : same c e (κ i)
    · simp only [h1, same_trans h1 h, ite_true]
    · have h2 : ¬ same c e (κ (i + 1)) := fun h2 => h1 (same_trans h2 (same_symm h))
      simp only [h1, h2, ite_false, cnt_succ]; rfl
  · intro i hi h
    unfold lab
    by_cases h1 : same c e (κ i)
    · simp only [h1, same_trans h1 h, ite_true]
    · have h2 : ¬ same c e (κ 0) := fun h2 => h1 (same_trans h2 (same_symm h))
      have h3 : cnt (fun i => same c e (κ i)) i = cnt (fun i => same c e (κ i)) n := by rw [← hi, cnt_succ, ite_eq_right h1, add_zero]
      simp only [h1, h2, ite_false, h3, ite_true]
      simp [cnt]

/-! ## Rings -/

theorem ring_iff {w : List K} : Ring w ↔ (∀ i, i + 1 < w.length → w.getD i 0 ≠ w.getD (i + 1) 0) ∧ ∀ i, i + 1 = w.length → w.getD i 0 ≠ w.getD 0 0 := by
  cases w with
  | nil => simp [Ring]
  | cons x t =>
    have e : (x :: t) ++ (x :: t).head?.toList = (x :: t) ++ [x] := rfl
    rw [Ring, e, List.isChain_iff_getElem]
    have g : ∀ i (h : i < ((x :: t) ++ [x]).length), ((x :: t) ++ [x])[i] = ((x :: t) ++ [x]).getD i 0 := fun i h => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl
    have last : ((x :: t) ++ [x]).getD (x :: t).length 0 = x := by rw [getD_app' _ _ _ _ le_rfl]; simp
    constructor
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have := h i (by simp at hi ⊢; omega)
        rwa [g, g, getD_app _ _ _ _ (by omega), getD_app _ _ _ _ hi] at this
      · have := h i (by simp at hi ⊢; omega)
        rwa [g, g, getD_app _ _ _ _ (by omega), hi, last] at this
    · rintro ⟨h1, h2⟩ i hi
      rw [g, g]
      rcases Nat.lt_or_ge (i + 1) (x :: t).length with h | h
      · rw [getD_app _ _ _ _ (by omega), getD_app _ _ _ _ h]; exact h1 i h
      · have : i + 1 = (x :: t).length := by simp at hi h ⊢; omega
        rw [getD_app _ _ _ _ (by omega), this, last]; exact h2 i this

theorem sw_len (c : K) (s : ℕ → Bool) (w : List K) : (sw c s w).length = w.length := by simp [sw]

theorem sw_at (c : K) (s : ℕ → Bool) (w : List K) {i : ℕ} (h : i < w.length) : (sw c s w).getD i 0 = if s i then w.getD i 0 + c else w.getD i 0 := by
  simp [sw, List.getD_eq_getElem?_getD, h]

theorem flip_ne : ∀ (c x y : K) (s t : Bool), x ≠ y → (same c x y → s = t) → (if s then x + c else x) ≠ if t then y + c else y := by decide

/-- Swapping chains keeps neighbors different. -/
theorem ring_sw {c : K} {w : List K} {r : ℕ → ℕ → Prop} (h : Ring w) (a : Adm c w.length (fun i => w.getD i 0) r) {s : ℕ → Bool}
    (hs : ∀ i j, i < w.length → j < w.length → r i j → s i = s j) : Ring (sw c s w) := by
  rw [ring_iff] at h ⊢
  rw [sw_len]
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [sw_at _ _ _ (by omega), sw_at _ _ _ hi]
    exact flip_ne _ _ _ _ _ (h.1 i hi) fun h' => hs _ _ (by omega) hi (a.adj hi h')
  · rw [sw_at _ _ _ (by omega), sw_at _ _ _ (by omega)]
    exact flip_ne _ _ _ _ _ (h.2 i hi) fun h' => hs _ _ (by omega) (by omega) (a.clo hi h')

/-- All colorings of a ring are a consistent set. -/
theorem cons_full (n : ℕ) : Cons fun w => w.length = n ∧ Ring w := by
  rintro w ⟨h1, h2⟩ c hc
  exact ⟨_, gap_adm hc 0 _ _, fun s hs => ⟨by rw [sw_len, h1], ring_sw h2 (gap_adm hc 0 _ _) hs⟩⟩

/-! ## The wheel -/

set_option synthInstance.maxHeartbeats 200000 in
theorem flip_two (c x y z : K) (s : Bool) (hc : c ≠ 0) (h : x ≠ y) (h1 : same c x y) (h2 : same c x z) :
    z = (if s then x + c else x) ∨ z = if s then y + c else y := by
  have a : ∀ c x y z : K, c ≠ 0 ∧ x ≠ y ∧ same c x y ∧ same c x z → z = x ∨ z = y := by decide
  have b : ∀ c x y z : K, c ≠ 0 ∧ x ≠ y ∧ same c x y ∧ same c x z → z = x + c ∨ z = y + c := by decide
  cases s
  · simpa using a c x y z ⟨hc, h, h1, h2⟩
  · simpa using b c x y z ⟨hc, h, h1, h2⟩

/-- Chains with two different colors in both pairs keep all four colors. -/
theorem keep4 {c : K} (hc : c ≠ 0) {w : List K} {r : ℕ → ℕ → Prop} (a : Adm c w.length (fun i => w.getD i 0) r) {s : ℕ → Bool}
    (hs : ∀ i j, i < w.length → j < w.length → r i j → s i = s j) {i j p q : ℕ} (hi : i < w.length) (hj : j < w.length) (hp : p < w.length) (hq : q < w.length)
    (h1 : r i j) (h2 : w.getD i 0 ≠ w.getD j 0) (h3 : r p q) (h4 : w.getD p 0 ≠ w.getD q 0) (h5 : ¬ same c (w.getD i 0) (w.getD p 0)) (z : K) : z ∈ sw c s w := by
  have key : ∀ i j, i < w.length → j < w.length → r i j → w.getD i 0 ≠ w.getD j 0 → same c (w.getD i 0) z → z ∈ sw c s w := by
    intro i j hi hj h h' h''
    have mem : ∀ i, i < w.length → (sw c s w).getD i 0 ∈ sw c s w := fun i hi => by
      rw [← sw_len c s w] at hi; simp [List.getD_eq_getElem?_getD, hi]
    rcases flip_two c _ _ z (s i) hc h' (a.ty hi hj h) h'' with e | e
    · have := mem i hi; rwa [sw_at _ _ _ hi, ← e] at this
    · have := mem j hj; rwa [sw_at _ _ _ hj, ← hs i j hi hj h, ← e] at this
  by_cases hz : same c (w.getD i 0) z
  · exact key i j hi hj h1 h2 hz
  · exact key p q hp hq h3 h4 (same_other c _ _ _ hc h5 hz)

theorem same_iff_not : ∀ c x y z : K, c ≠ 0 → ¬ same c x y → (same c x z ↔ ¬ same c y z) := by decide
theorem two_col : ∀ c x y z : K, same c x y → same c x z → y ≠ x → z ≠ x → y = z := by decide

theorem cut_nc {n p u v : ℕ} (hu : u + 1 = p ∨ p = 0 ∧ u + 1 = n) (hv : v = p + 1) (L : ℕ → ℕ)
    (hL : ∀ i, L i = if i = p then 0 else if i = u ∨ i = v then 1 else if i % 2 = 0 then 2 else i + 3) : NC n fun i j => L i = L j := by
  have key : ∀ i, (i = p ∧ L i = 0) ∨ (i ≠ p ∧ (i = u ∨ i = v) ∧ L i = 1) ∨ (i ≠ p ∧ i ≠ u ∧ i ≠ v ∧ i % 2 = 0 ∧ L i = 2) ∨ (i ≠ p ∧ i ≠ u ∧ i ≠ v ∧ i % 2 = 1 ∧ L i = i + 3) := fun i => by
    rw [hL]; split_ifs <;> omega
  refine nc_lab _ fun a b c d h1 h2 h3 h4 h h' => ?_
  rcases key a with ka | ka | ka | ka <;> rcases key c with kc | kc | kc | kc <;> first | omega | (rcases key b with kb | kb | kb | kb <;> first | omega | (have := key d; omega))

/-- If the two pairs alternate round a ring of length at least 6, some vertex can be cut off. -/
theorem alt_adm {c : K} (hc : c ≠ 0) {n : ℕ} (hn : 5 ≤ n) (f : ℕ → K) (h1 : ∀ i, i + 1 < n → ¬ same c (f i) (f (i + 1)))
    (h2 : ∀ i, i + 1 = n → ¬ same c (f i) (f 0)) (h4 : ∀ z, ∃ i < n, f i = z) :
    ∃ r, Adm c n f r ∧ ∃ i j p q, i < n ∧ j < n ∧ p < n ∧ q < n ∧ r i j ∧ f i ≠ f j ∧ r p q ∧ f p ≠ f q ∧ ¬ same c (f i) (f p) := by
  have t0 : ∀ i, i < n → (same c (f 0) (f i) ↔ i % 2 = 0) := by
    intro i
    induction i with
    | zero => exact fun _ => iff_of_true (same_refl _ _) rfl
    | succ i ih =>
      intro hi
      have a := ih (by omega)
      have b := same_iff_not c _ _ (f 0) hc (h1 i hi)
      have e1 : same c (f i) (f 0) ↔ same c (f 0) (f i) := ⟨same_symm, same_symm⟩
      have e2 : same c (f (i + 1)) (f 0) ↔ same c (f 0) (f (i + 1)) := ⟨same_symm, same_symm⟩
      rw [e1, e2, a] at b
      by_cases h : same c (f 0) (f (i + 1)) <;> simp only [h, not_true, not_false_iff, iff_true, iff_false, true_iff, false_iff] at b ⊢ <;> omega
  have ev : n % 2 = 0 := by
    have a := h2 (n - 1) (by omega)
    have b := t0 (n - 1) (by omega)
    have : ¬ (n - 1) % 2 = 0 := fun h => a (same_symm (b.2 h))
    omega
  have ty : ∀ i j, i < n → j < n → (same c (f i) (f j) ↔ i % 2 = j % 2) := by
    intro i j hi hj
    constructor
    · intro h
      by_cases a : i % 2 = 0
      · have := (t0 j hj).1 (same_trans ((t0 i hi).2 a) h); omega
      · have : ¬ j % 2 = 0 := fun b => a ((t0 i hi).1 (same_trans ((t0 j hj).2 b) (same_symm h))); omega
    · intro h
      by_cases a : i % 2 = 0
      · exact same_trans (same_symm ((t0 i hi).2 a)) ((t0 j hj).2 (by omega))
      · have a' : ¬ same c (f 0) (f i) := fun h => a ((t0 i hi).1 h)
        have b' : ¬ same c (f 0) (f j) := fun h' => a (by have := (t0 j hj).1 h'; omega)
        exact same_other c (f 0) _ _ hc a' b'
  -- both colors of each pair occur
  have both : ∀ i, i < n → ∃ j < n, j % 2 = i % 2 ∧ f j ≠ f i := fun i hi => by
    obtain ⟨j, hj, e⟩ := h4 (f i + c)
    exact ⟨j, hj, ((ty i j hi hj).1 (e ▸ .inr rfl)).symm, by rw [e]; simpa using hc⟩
  -- two even places between different colors
  let g : ℕ → K := fun k => f (2 * k + 1)
  have hg : ∃ k, 2 * k + 1 < n ∧ g k ≠ g 0 := by
    obtain ⟨j, hj, e, e'⟩ := both 1 (by omega)
    refine ⟨j / 2, by omega, ?_⟩
    show f (2 * (j / 2) + 1) ≠ f 1
    rwa [show 2 * (j / 2) + 1 = j by omega]
  classical
  obtain ⟨k, ⟨k1, k2⟩, kmin⟩ : ∃ k, (2 * k + 1 < n ∧ g k ≠ g 0) ∧ ∀ j < k, ¬ (2 * j + 1 < n ∧ g j ≠ g 0) := ⟨Nat.find hg, Nat.find_spec hg, fun j hj => Nat.find_min hg hj⟩
  have hl : ∃ l, k ≤ l ∧ 2 * l + 1 < n ∧ g l ≠ g 0 ∧ (2 * l + 3 < n → g (l + 1) = g 0) := by
    by_contra hh
    push Not at hh
    have : ∀ d, 2 * (k + d) + 1 < n ∧ g (k + d) ≠ g 0 := by
      intro d
      induction d with
      | zero => exact ⟨k1, k2⟩
      | succ d ih => have := hh (k + d) (by omega) ih.1 ih.2; exact ⟨by omega, this.2⟩
    have := (this n).1; omega
  obtain ⟨l, l0, l1, l2, l3⟩ := hl
  have k0 : k ≠ 0 := fun h => k2 (by rw [h])
  -- a place `p`, its neighbors `u`, `v`
  have main : ∀ p u v q, p < n → q < n → p % 2 = 0 → q % 2 = 0 → q ≠ p → f q = f p → (u + 1 = p ∨ p = 0 ∧ u + 1 = n) → v = p + 1 → f u ≠ f v →
      ∃ r, Adm c n f r ∧ ∃ i j p q, i < n ∧ j < n ∧ p < n ∧ q < n ∧ r i j ∧ f i ≠ f j ∧ r p q ∧ f p ≠ f q ∧ ¬ same c (f i) (f p) := by
    intro p u v q hp hq ep eq qp fq hu hv fuv
    let L : ℕ → ℕ := fun i => if i = p then 0 else if i = u ∨ i = v then 1 else if i % 2 = 0 then 2 else i + 3
    have hN : NC n fun i j => L i = L j := by
      exact cut_nc hu hv L fun _ => rfl
    have par : ∀ i j, i < n → j < n → L i = L j → i % 2 = j % 2 := by
      intro i j hi hj h
      simp only [L] at h
      split_ifs at h <;> omega
    obtain ⟨s, hs, es, fs⟩ := both p hp
    refine ⟨_, { hN with ty := fun {i j} hi hj h => (ty i j hi hj).2 (par i j hi hj h), adj := fun hi h => absurd h (h1 _ hi), clo := fun hi h => absurd h (h2 _ hi) },
      u, v, q, s, by omega, by omega, hq, hs, ?_, fuv, ?_, by rw [fq]; exact fs.symm, fun h => ?_⟩
    · show L u = L v
      have u' : L u = 1 := by simp only [L]; rw [ite_eq_right (by omega), ite_eq_left (by simp)]
      have v' : L v = 1 := by simp only [L]; rw [ite_eq_right (by omega), ite_eq_left (by simp)]
      rw [u', v']
    · have : s ≠ p := fun h => fs (by rw [h])
      show L q = L s
      clear * - this qp eq es ep hu hv ev hN hp hq hs
      have q' : L q = 2 := by simp only [L]; rw [ite_eq_right qp, ite_eq_right (by omega), ite_eq_left eq]
      have s' : L s = 2 := by simp only [L]; rw [ite_eq_right this, ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [q', s']
    · have := (ty u q (by omega) hq).1 h; omega
  have g1 : g (k - 1) = g 0 := by
    by_contra h; exact kmin (k - 1) (by omega) ⟨by omega, h⟩
  by_cases c1 : ∃ q < n, q % 2 = 0 ∧ q ≠ 2 * k ∧ f q = f (2 * k)
  · obtain ⟨q, q1, q2, q3, q4⟩ := c1
    refine main (2 * k) (2 * (k - 1) + 1) (2 * k + 1) q (by omega) q1 (by omega) q2 q3 q4 (by omega) rfl ?_
    show g (k - 1) ≠ g k
    rw [g1]; exact k2.symm
  obtain ⟨p', hp'⟩ : ∃ p', p' = if 2 * l + 3 < n then 2 * l + 2 else 0 := ⟨_, rfl⟩
  have p1 : p' < n ∧ p' % 2 = 0 ∧ p' ≠ 2 * k := by split_ifs at hp' <;> omega
  by_cases c2 : ∃ q < n, q % 2 = 0 ∧ q ≠ p' ∧ f q = f p'
  · obtain ⟨q, q1, q2, q3, q4⟩ := c2
    refine main p' (2 * l + 1) (p' + 1) q p1.1 q1 p1.2.1 q2 q3 q4 (by split_ifs at hp' <;> omega) rfl ?_
    split_ifs at hp' with h
    · rw [hp']; show g l ≠ g (l + 1); rw [l3 h]; exact l2
    · rw [hp']; exact l2
  exfalso
  obtain ⟨q, q1, q2, q3, q4⟩ : ∃ q < n, q % 2 = 0 ∧ q ≠ 2 * k ∧ q ≠ p' := by
    by_cases a0 : 0 ≠ 2 * k ∧ 0 ≠ p'
    · exact ⟨0, by omega, rfl, a0.1, a0.2⟩
    by_cases a2 : 2 ≠ 2 * k ∧ 2 ≠ p'
    · exact ⟨2, by omega, rfl, a2.1, a2.2⟩
    exact ⟨4, by omega, rfl, by omega, by omega⟩
  refine c1 ⟨p', p1.1, p1.2.1, p1.2.2, ?_⟩
  refine two_col c (f q) _ _ ((ty _ _ q1 p1.1).2 (by omega)) ((ty _ _ q1 (by omega)).2 (by omega)) ?_ ?_
  · exact fun h => c2 ⟨q, q1, q2, q4, h.symm⟩
  · exact fun h => c1 ⟨q, q1, q2, q3, h.symm⟩

/-- **The colorings of a ring of length at least 5 that use all four colors are a consistent set.** -/
theorem cons_four {n : ℕ} (hn : 5 ≤ n) : Cons fun w => w.length = n ∧ Ring w ∧ ∀ z, z ∈ w := by
  rintro w ⟨rfl, h2, h3⟩ c hc
  have pos : ∀ z, ∃ i < w.length, w.getD i 0 = z := fun z => by
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem (h3 z)
    exact ⟨i, hi, by simpa [List.getD_eq_getElem?_getD, hi] using e⟩
  suffices h : ∃ r, Adm c w.length (fun i => w.getD i 0) r ∧ ∃ i j p q, i < w.length ∧ j < w.length ∧ p < w.length ∧ q < w.length ∧ r i j ∧ w.getD i 0 ≠ w.getD j 0 ∧ r p q ∧
      w.getD p 0 ≠ w.getD q 0 ∧ ¬ same c (w.getD i 0) (w.getD p 0) by
    obtain ⟨r, a, i, j, p, q, hi, hj, hp, hq, r1, r2, r3, r4, r5⟩ := h
    exact ⟨r, a, fun s hs => ⟨sw_len _ _ _, ring_sw h2 a hs, keep4 hc a hs hi hj hp hq r1 r2 r3 r4 r5⟩⟩
  have R := ring_iff.1 h2
  -- two neighbors in one pair: join the other pair
  have run : ∀ i j, i < w.length → j < w.length → (∀ r, Adm c w.length (fun i => w.getD i 0) r → r i j) → w.getD i 0 ≠ w.getD j 0 →
      ∃ r, Adm c w.length (fun i => w.getD i 0) r ∧ ∃ i j p q, i < w.length ∧ j < w.length ∧ p < w.length ∧ q < w.length ∧ r i j ∧ w.getD i 0 ≠ w.getD j 0 ∧ r p q ∧
      w.getD p 0 ≠ w.getD q 0 ∧ ¬ same c (w.getD i 0) (w.getD p 0) := by
    intro i j hi hj hr hne
    obtain ⟨e, he⟩ : ∃ e, ¬ same c (w.getD i 0) e := by
      have : ∀ c x : K, ∃ e, ¬ same c x e := by decide
      exact this _ _
    obtain ⟨p, hp, ep⟩ := pos e
    obtain ⟨q, hq, eq⟩ := pos (e + c)
    have a := gap_adm hc e w.length fun i => w.getD i 0
    refine ⟨_, a, i, j, p, q, hi, hj, hp, hq, hr _ a, hne, ?_, by rw [ep, eq]; simpa using hc, by rwa [ep]⟩
    simp only [lab, ep, eq, same_refl, show same c e (e + c) from .inr rfl, ite_true]
  by_cases c1 : ∃ i, i + 1 < w.length ∧ same c (w.getD i 0) (w.getD (i + 1) 0)
  · obtain ⟨i, hi, h⟩ := c1
    exact run i (i + 1) (by omega) hi (fun r a => a.adj hi h) (R.1 i hi)
  by_cases c2 : ∃ i, i + 1 = w.length ∧ same c (w.getD i 0) (w.getD 0 0)
  · obtain ⟨i, hi, h⟩ := c2
    exact run i 0 (by omega) (by omega) (fun r a => a.clo hi h) (R.2 i hi)
  exact alt_adm hc hn _ (fun i hi h => c1 ⟨i, hi, h⟩) (fun i hi h => c2 ⟨i, hi, h⟩) pos

end FCT.Fusion

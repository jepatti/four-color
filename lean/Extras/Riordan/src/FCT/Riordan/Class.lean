import FCT.Riordan.Count
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Every Kempe class satisfies the ring equations -/

namespace FCT.Riordan

open Finset

/-! ## The equation as one alternating sum -/

theorem rot_expand {c : K} (hc : c ≠ 0) (f : Fn) (w : List K) : rot c f w = ∑ i ∈ range w.length, if w.getD i 0 = 0 ∨ w.getD i 0 = c then 0 else
    (if (w.take i).sum = 0 ∨ (w.take i).sum = c then 1 else -1) * f (w.set i (w.getD i 0 + c)) := by
  induction w generalizing f with
  | nil => simp [rot]
  | cons y w ih =>
    rw [List.length_cons, sum_range_succ', rot, ih]
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, List.set_cons_succ, List.set_cons_zero, true_or, ite_true, one_mul]
    by_cases h : y = 0 ∨ y = c
    · simp only [ite_eq_left h, add_zero, sum_same y _ c h]
    · simp only [ite_eq_right h, sum_flip y _ c hc h]
      rw [sub_eq_add_neg, add_comm, ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> first | tauto | ring

/-! ## Colorings and chains -/

/-- Equal or paired by `c`. -/
def alike (c x y : K) : Prop := x + y = 0 ∨ x + y = c
instance (c x y : K) : Decidable (alike c x y) := by unfold alike; infer_instance

set_option linter.unusedSectionVars false
variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The edges inside the two color pairs. Its connected pieces are the Kempe chains. -/
def chains (G : SimpleGraph V) (c : K) (φ : V → K) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ alike c (φ u) (φ v)
  symm := ⟨fun u v h => ⟨h.1.symm, by unfold alike; rw [add_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

/-- Swap the colors on the chains in `s`. -/
def swap (c : K) (s : V → Prop) [DecidablePred s] (φ : V → K) : V → K := fun v => if s v then φ v + c else φ v

/-- A set of colorings closed under Kempe swaps, such as one Kempe class or the set of all colorings. -/
structure Closed (G : SimpleGraph V) (S : Finset (V → K)) : Prop where
  proper : ∀ φ ∈ S, ∀ u v, G.Adj u v → φ u ≠ φ v
  swap : ∀ φ ∈ S, ∀ c, c ≠ 0 → ∀ (s : V → Prop) [DecidablePred s], (∀ u v, (chains G c φ).Adj u v → (s u ↔ s v)) → swap c s φ ∈ S

/-- The next place on a closed walk of length `n`. -/
def nx (n i : ℕ) : ℕ := if i + 1 < n then i + 1 else 0

/-- `p 0, …, p (n-1)` is a closed walk round the outside of `G`: two paths between places that alternate on the walk always meet. This is the only fact about the plane that is used. -/
structure Outer (G : SimpleGraph V) (n : ℕ) (p : ℕ → V) : Prop where
  adj : ∀ i < n, G.Adj (p i) (p (nx n i))
  meet : ∀ i j k l, i ≤ j → j ≤ k → k ≤ l → l < n → ∀ (P : G.Walk (p i) (p k)) (Q : G.Walk (p j) (p l)), ∃ z ∈ P.support, z ∈ Q.support

/-- The color differences along the walk. -/
def word (n : ℕ) (p : ℕ → V) (φ : V → K) : List K := (List.range n).map fun i => φ (p i) + φ (p (nx n i))

/-- How many colorings in `S` read `w` along the walk. -/
def count (S : Finset (V → K)) (n : ℕ) (p : ℕ → V) : Fn := fun w => (#{φ ∈ S | word n p φ = w} : ℚ)

theorem alike_symm {c x y : K} (h : alike c x y) : alike c y x := by unfold alike at *; rwa [add_comm]
theorem alike_trans : ∀ {c x y z : K}, alike c x y → alike c y z → alike c x z := by
  have : ∀ x y c z : K, alike c x y → alike c y z → alike c x z := by decide
  exact fun {c x y z} => this x y c z
theorem alike_other : ∀ {c a x y : K}, c ≠ 0 → ¬ alike c x y → (alike c a x ↔ ¬ alike c a y) := by decide
theorem alike_shift : ∀ (c x y : K) (s t : Bool), alike c (if s then x + c else x) (if t then y + c else y) ↔ alike c x y := by decide

theorem chains_swap (G : SimpleGraph V) (c : K) (s : V → Prop) [DecidablePred s] (φ : V → K) : chains G c (swap c s φ) = chains G c φ := by
  ext u v
  have := alike_shift c (φ u) (φ v) (decide (s u)) (decide (s v))
  simp only [decide_eq_true_eq] at this
  exact and_congr_right fun _ => this

theorem reach_alike {G : SimpleGraph V} {c : K} {φ : V → K} {u v : V} (h : (chains G c φ).Reachable u v) : alike c (φ u) (φ v) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .inl (two _)
  | cons h _ ih => exact alike_trans h.2 ih

/-- Chains do not cross. -/
theorem reach_nc {G : SimpleGraph V} {n : ℕ} {p : ℕ → V} (hp : Outer G n p) {c : K} {φ : V → K} {i j k l : ℕ} (h1 : i ≤ j) (h2 : j ≤ k) (h3 : k ≤ l) (h4 : l < n)
    (h : (chains G c φ).Reachable (p i) (p k)) (h' : (chains G c φ).Reachable (p j) (p l)) : (chains G c φ).Reachable (p i) (p j) := by
  obtain ⟨P⟩ := h
  obtain ⟨Q⟩ := h'
  have le : chains G c φ ≤ G := fun u v h => h.1
  obtain ⟨z, z1, z2⟩ := hp.meet i j k l h1 h2 h3 h4 (P.mapLe le) (Q.mapLe le)
  rw [SimpleGraph.Walk.support_mapLe_eq_support] at z1 z2
  exact ⟨(P.takeUntil z z1).append (Q.takeUntil z z2).reverse⟩

/-- Distance on the walk, forward from `a`. -/
def dst (n a x : ℕ) : ℕ := if a ≤ x then x - a else x + n - a

/-- The last place of a chain, going forward from `a`. -/
theorem exists_last (n : ℕ) (r : ℕ → Prop) {a : ℕ} (ha : a < n) (h : r a) : ∃ b < n, r b ∧ ∀ x < n, r x → dst n a x ≤ dst n a b := by
  classical
  obtain ⟨b, hb, h'⟩ := exists_max_image ((range n).filter r) (dst n a) ⟨a, by simp [ha, h]⟩
  simp only [mem_filter, mem_range, and_imp] at hb h'
  exact ⟨b, hb.1, hb.2, h'⟩

/-- Everything between the ends of a chain stays between them. -/
theorem inside {G : SimpleGraph V} {n : ℕ} {p : ℕ → V} (hp : Outer G n p) {c : K} {φ : V → K} {a b x y : ℕ} (ha : a < n) (hb : b < n) (hx : x < n) (hy : y < n)
    (hab : (chains G c φ).Reachable (p a) (p b)) (hl : ∀ x < n, (chains G c φ).Reachable (p a) (p x) → dst n a x ≤ dst n a b)
    (h : (chains G c φ).Reachable (p x) (p y)) (hxb : dst n a x ≤ dst n a b) : dst n a y ≤ dst n a b := by
  by_contra hn
  refine hn (hl y hy ?_)
  have N := fun {i j k l} => reach_nc hp (c := c) (φ := φ) (i := i) (j := j) (k := k) (l := l)
  unfold dst at hxb hn
  by_cases h1 : a ≤ x <;> by_cases h2 : a ≤ b <;> by_cases h3 : a ≤ y <;> simp only [h1, h2, h3, ite_true, ite_false] at hxb hn <;> try omega
  · exact (N (i := a) (j := x) (k := b) (l := y) (by omega) (by omega) (by omega) hy hab h).trans h
  · exact (N (i := y) (j := a) (k := x) (l := b) (by omega) (by omega) (by omega) hb h.symm hab).symm
  · exact hab.trans (N (i := b) (j := y) (k := a) (l := x) (by omega) (by omega) (by omega) hx hab.symm h.symm)
  · exact (hab.trans (N (i := x) (j := b) (k := y) (l := a) (by omega) (by omega) (by omega) ha h hab.symm).symm).trans h

/-- The swap that changes the walk only at edge `i` and at the last edge `b`. -/
theorem edge_swap {n a b i k : ℕ} (hi : i < n) (ha : a = nx n i) (hb : b < n) (hbi : b ≠ i) (hk : k < n) :
    (dst n a k ≤ dst n a b ↔ dst n a (nx n k) ≤ dst n a b) ↔ ¬ (k = i ∨ k = b) := by
  subst ha
  unfold dst nx
  split_ifs <;> omega

theorem flip_edge : ∀ (c x y : K) (s t : Bool), (if s then x + c else x) + (if t then y + c else y) = x + y + if s = t then 0 else c := by decide

theorem word_get {n : ℕ} {p : ℕ → V} {φ : V → K} {i : ℕ} (hi : i < n) : (word n p φ).getD i 0 = φ (p i) + φ (p (nx n i)) := by
  simp [word, List.getD_eq_getElem?_getD, hi]

theorem word_ext {n : ℕ} {p : ℕ → V} {φ : V → K} {w : List K} (hw : w.length = n) : word n p φ = w ↔ ∀ k < n, φ (p k) + φ (p (nx n k)) = w.getD k 0 := by
  constructor
  · rintro rfl k hk; exact (word_get hk).symm
  · intro h
    refine List.ext_getElem (by simp [word, hw]) fun k h1 h2 => ?_
    have := h k (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at this
    simpa [word] using this

theorem word_take {n : ℕ} {p : ℕ → V} {φ : V → K} : ∀ {i : ℕ}, i < n → ((word n p φ).take i).sum = φ (p 0) + φ (p i) := by
  intro i
  induction i with
  | zero => intro _; simp [two]
  | succ i ih =>
    intro hi
    have hl : i < (word n p φ).length := by simp [word]; omega
    rw [List.take_succ_eq_append_getElem hl, List.sum_append, ih (by omega), List.sum_singleton]
    have e : (word n p φ)[i] = φ (p i) + φ (p (i + 1)) := by simp [word, nx, hi]
    have h3 : ∀ x y z : K, x + y + (y + z) = x + z := by decide
    rw [e, h3]

/-- **The ring equations hold in every set of colorings closed under Kempe swaps**, so in every single Kempe class. -/
theorem class_rot {G : SimpleGraph V} {S : Finset (V → K)} (hS : Closed G S) {n : ℕ} {p : ℕ → V} (hp : Outer G n p) {c : K} (hc : c ≠ 0) (w : List K) : rot c (count S n p) w = 0 := by
  classical
  by_cases hw : w.length = n
  swap
  · rw [rot_expand hc]
    refine sum_eq_zero fun i _ => ?_
    split_ifs
    · rfl
    all_goals
      rw [mul_eq_zero]; right
      rw [count, Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro φ _ h
      have := congrArg List.length h
      simp [word] at this; exact hw this.symm
  -- the terms of the equation, one for each coloring
  let P : Finset (ℕ × (V → K)) := (range n ×ˢ S).filter fun x => ¬ alike c (x.2 (p x.1)) (x.2 (p (nx n x.1))) ∧ word n p x.2 = w.set x.1 (w.getD x.1 0 + c)
  let sg : ℕ × (V → K) → ℚ := fun x => if alike c (x.2 (p 0)) (x.2 (p x.1)) then 1 else -1
  have swc : ∀ y : K, (y + c = 0 ∨ y + c = c) ↔ (y = 0 ∨ y = c) := by
    have : ∀ y c : K, (y + c = 0 ∨ y + c = c) ↔ (y = 0 ∨ y = c) := by decide
    exact fun y => this y c
  have getw : ∀ i < n, ∀ φ, word n p φ = w.set i (w.getD i 0 + c) → φ (p i) + φ (p (nx n i)) = w.getD i 0 + c := fun i hi φ h => by
    rw [← word_get hi, h]; simp [List.getD_eq_getElem?_getD, hw, hi]
  have E : rot c (count S n p) w = ∑ x ∈ P, sg x := by
    rw [rot_expand hc, hw, sum_filter, sum_product]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [count, card_filter, Nat.cast_sum, mul_sum]
    split_ifs with h h'
    · refine (sum_eq_zero fun φ _ => ?_).symm
      split_ifs with h2 <;> [skip; rfl]
      exact absurd (by unfold alike; rw [getw i hi φ h2.2, swc]; exact h) h2.1
    all_goals
      refine sum_congr rfl fun φ _ => ?_
      by_cases h2 : word n p φ = w.set i (w.getD i 0 + c)
      · have h3 : ¬ alike c (φ (p i)) (φ (p (nx n i))) := by unfold alike; rw [getw i hi φ h2, swc]; exact h
        have h4 : (w.take i).sum = φ (p 0) + φ (p i) := by
          rw [← word_take hi, h2, List.take_set_of_le le_rfl]
        rw [h4] at h'
        have h5 : sg (i, φ) = if alike c (φ (p 0)) (φ (p i)) then 1 else -1 := rfl
        simp only [h2, h3, ite_true, not_false_iff, and_self, h5]
        first | rw [ite_eq_left (show alike c _ _ from h')] | rw [ite_eq_right (show ¬ alike c _ _ from h')]
        simp
      · rw [ite_eq_right h2, ite_eq_right fun h => h2 h.2]; simp
  rw [E]
  -- the last place of the chain that starts right after edge `i`
  have nl : ∀ i, i < n → nx n i < n := fun i hi => by unfold nx; split_ifs <;> omega
  have ex : ∀ (i : ℕ) (H : SimpleGraph V), ∃ b, i < n → b < n ∧ H.Reachable (p (nx n i)) (p b) ∧ ∀ x < n, H.Reachable (p (nx n i)) (p x) → dst n (nx n i) x ≤ dst n (nx n i) b := by
    intro i H
    by_cases hi : i < n
    · obtain ⟨b, h1, h2, h3⟩ := exists_last n (fun x => H.Reachable (p (nx n i)) (p x)) (nl i hi) (.refl _)
      exact ⟨b, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose L hL using ex
  let s : ℕ → SimpleGraph V → V → Prop := fun i H v => ∃ x < n, dst n (nx n i) x ≤ dst n (nx n i) (L i H) ∧ H.Reachable (p x) v
  let T : ℕ × (V → K) → ℕ × (V → K) := fun x => (L x.1 (chains G c x.2), swap c (s x.1 (chains G c x.2)) x.2)
  have memP : ∀ x, x ∈ P ↔ x.1 < n ∧ x.2 ∈ S ∧ ¬ alike c (x.2 (p x.1)) (x.2 (p (nx n x.1))) ∧ word n p x.2 = w.set x.1 (w.getD x.1 0 + c) := fun x => by
    simp only [P, mem_filter, mem_product, mem_range, and_assoc]
  -- the last edge is not the first, and it joins two different pairs
  have last : ∀ i φ, i < n → ¬ alike c (φ (p i)) (φ (p (nx n i))) → L i (chains G c φ) ≠ i ∧ ¬ alike c (φ (p (L i (chains G c φ)))) (φ (p (nx n (L i (chains G c φ))))) := by
    intro i φ hi h
    obtain ⟨h1, h2, h3⟩ := hL i (chains G c φ) hi
    set b := L i (chains G c φ)
    have hbi : b ≠ i := fun e => h (alike_symm (by have := reach_alike h2; rwa [e] at this))
    refine ⟨hbi, fun h' => ?_⟩
    have r : (chains G c φ).Reachable (p b) (p (nx n b)) := SimpleGraph.Adj.reachable (show (chains G c φ).Adj _ _ from ⟨hp.adj b h1, h'⟩)
    have h4 := h3 _ (nl b h1) (h2.trans r)
    exact (edge_swap hi rfl h1 hbi h1).1 (iff_of_true le_rfl h4) (.inr rfl)
  have onring : ∀ i φ, i < n → ∀ y < n, (s i (chains G c φ) (p y) ↔ dst n (nx n i) y ≤ dst n (nx n i) (L i (chains G c φ))) := by
    intro i φ hi y hy
    obtain ⟨h1, h2, h3⟩ := hL i (chains G c φ) hi
    exact ⟨fun ⟨x, hx, h4, h5⟩ => inside hp (nl i hi) h1 hx hy h2 h3 h5 h4, fun h => ⟨y, hy, h, .refl _⟩⟩
  have hT : ∀ x ∈ P, T x ∈ P := by
    rintro ⟨i, φ⟩ hx
    obtain ⟨hi, hφ, h1, h2⟩ := (memP _).1 hx
    simp only at hi hφ h1 h2
    obtain ⟨b1, b2, b3⟩ := hL i (chains G c φ) hi
    obtain ⟨c1, c2⟩ := last i φ hi h1
    have key := onring i φ hi
    refine (memP _).2 ⟨b1, ?_, ?_, ?_⟩
    · exact hS.swap φ hφ c hc _ fun u v h => ⟨fun ⟨x, h3, h4, h5⟩ => ⟨x, h3, h4, h5.trans h.reachable⟩, fun ⟨x, h3, h4, h5⟩ => ⟨x, h3, h4, h5.trans h.symm.reachable⟩⟩
    · have := alike_shift c (φ (p (L i (chains G c φ)))) (φ (p (nx n (L i (chains G c φ))))) (decide (s i (chains G c φ) (p (L i (chains G c φ))))) (decide (s i (chains G c φ) (p (nx n (L i (chains G c φ))))))
      simp only [decide_eq_true_eq] at this
      exact fun h => c2 (this.1 h)
    · rw [word_ext (by simp [hw])]
      intro k hk
      have e1 := flip_edge c (φ (p k)) (φ (p (nx n k))) (decide (s i (chains G c φ) (p k))) (decide (s i (chains G c φ) (p (nx n k))))
      simp only [decide_eq_true_eq, decide_eq_decide] at e1
      have e2 := (word_ext (p := p) (φ := φ) (by simp [hw])).1 h2 k hk
      have e3 := edge_swap hi rfl b1 c1 hk
      rw [← key k hk, ← key _ (nl k hk)] at e3
      show (if s i (chains G c φ) (p k) then φ (p k) + c else φ (p k)) + (if s i (chains G c φ) (p (nx n k)) then φ (p (nx n k)) + c else φ (p (nx n k))) = _
      rw [e1, e2]
      have cc : ∀ x c : K, x + c + c = x := by decide
      have gs : ∀ j, (w.set j (w.getD j 0 + c)).getD k 0 = if k = j then w.getD k 0 + c else w.getD k 0 := fun j => by
        by_cases h : k = j
        · subst h; simp [List.getD_eq_getElem?_getD, hw, hk]
        · simp [List.getD_eq_getElem?_getD, h, Ne.symm h]
      rw [gs, gs]
      show _ = if k = L i (chains G c φ) then _ else _
      by_cases k1 : k = i
      · have : ¬ k = L i (chains G c φ) := fun h => c1 (h.symm.trans k1)
        rw [ite_eq_right (fun h => e3.1 h (.inl k1)), ite_eq_left k1, ite_eq_right this, cc]
      · by_cases k2 : k = L i (chains G c φ)
        · rw [ite_eq_right (fun h => e3.1 h (.inr k2)), ite_eq_right k1, ite_eq_left k2]
        · rw [ite_eq_left (e3.2 (by tauto)), ite_eq_right k1, ite_eq_right k2, add_zero]
  have hsg : ∀ x ∈ P, sg (T x) = - sg x := by
    rintro ⟨i, φ⟩ hx
    obtain ⟨hi, hφ, h1, h2⟩ := (memP _).1 hx
    simp only at hi hφ h1 h2
    obtain ⟨b1, b2, b3⟩ := hL i (chains G c φ) hi
    have := alike_shift c (φ (p 0)) (φ (p (L i (chains G c φ)))) (decide (s i (chains G c φ) (p 0))) (decide (s i (chains G c φ) (p (L i (chains G c φ)))))
    simp only [decide_eq_true_eq] at this
    show (if alike c (if s i (chains G c φ) (p 0) then φ (p 0) + c else φ (p 0)) (if s i (chains G c φ) (p (L i (chains G c φ))) then φ (p (L i (chains G c φ))) + c else φ (p (L i (chains G c φ)))) then (1 : ℚ) else -1) = - if alike c (φ (p 0)) (φ (p i)) then 1 else -1
    have q1 : alike c (φ (p 0)) (φ (p (L i (chains G c φ)))) ↔ ¬ alike c (φ (p 0)) (φ (p i)) := by
      have r := reach_alike b2
      constructor
      · intro h h'; exact h1 (alike_trans (alike_symm h') (alike_trans h (alike_symm r)))
      · intro h
        exact alike_trans (by_contra fun h' => h ((alike_other hc h1).2 h')) r
    simp only [this, q1]
    split_ifs <;> simp
  have inj : Set.InjOn T P := by
    rintro ⟨i, φ⟩ hx ⟨j, ψ⟩ hy h
    obtain ⟨hi, hφ, h1, -⟩ := (memP _).1 hx
    obtain ⟨hj, hψ, h2, -⟩ := (memP _).1 hy
    simp only at hi hφ h1 hj hψ h2
    have e1 : L i (chains G c φ) = L j (chains G c ψ) := congrArg Prod.fst h
    have e2 : swap c (s i (chains G c φ)) φ = swap c (s j (chains G c ψ)) ψ := congrArg Prod.snd h
    have eH : chains G c φ = chains G c ψ := by rw [← chains_swap G c (s i (chains G c φ)) φ, e2, chains_swap]
    obtain ⟨b1, b2, b3⟩ := hL i (chains G c φ) hi
    obtain ⟨d1, d2, d3⟩ := hL j (chains G c ψ) hj
    rw [← eH] at e1 e2 d1 d2 d3
    rw [← e1] at d1 d2 d3
    have f1 := b3 _ (nl j hj) (b2.trans d2.symm)
    have f2 := d3 _ (nl i hi) (d2.trans b2.symm)
    have hij : i = j := by
      clear * - f1 f2 hi hj b1
      unfold dst nx at f1 f2
      split_ifs at f1 f2 <;> omega
    subst hij
    refine Prod.ext rfl (funext fun v => ?_)
    have := congrFun e2 v
    simp only [swap] at this
    split_ifs at this
    · exact add_right_cancel this
    · exact this
  have hT' : ∑ x ∈ P, sg (T x) = ∑ x ∈ P, sg x := by
    have im : P.image T = P := eq_of_subset_of_card_le (image_subset_iff.2 hT) (by rw [card_image_of_injOn inj])
    conv_rhs => rw [← im, sum_image inj]
  rw [sum_congr rfl hsg, sum_neg_distrib] at hT'
  linarith

/-- **Each Kempe class solves the ring equations.** -/
theorem class_sol {G : SimpleGraph V} {S : Finset (V → K)} (hS : Closed G S) {n : ℕ} {p : ℕ → V} (hp : Outer G n p) : count S n p ∈ Sol n := by
  refine ⟨fun w h => ?_, fun c hc w => class_rot hS hp hc w⟩
  have h : #{φ ∈ S | word n p φ = w} ≠ 0 := by simpa [count] using h
  obtain ⟨φ, hφ⟩ := card_ne_zero.1 h
  rw [mem_filter] at hφ
  obtain ⟨h1, rfl⟩ := hφ
  refine ⟨by simp [word], fun h0 => ?_, ?_⟩
  · simp only [word, List.mem_map, List.mem_range] at h0
    obtain ⟨i, hi, e⟩ := h0
    have : ∀ x y : K, x + y = 0 → x = y := by decide
    exact hS.proper φ h1 _ _ (hp.adj i hi) (this _ _ e)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [word]
    · have hl : n - 1 < (word n p φ).length := by simp [word]; omega
      have e : word n p φ = (word n p φ).take (n - 1) ++ [(word n p φ)[n - 1]] := by
        rw [← List.take_succ_eq_append_getElem hl, List.take_of_length_le (by simp [word]; omega)]
      have e2 : (word n p φ)[n - 1] = φ (p (n - 1)) + φ (p 0) := by simp [word, nx, show ¬ n - 1 + 1 < n by omega]
      rw [e, List.sum_append, word_take (by omega), List.sum_singleton, e2]
      have : ∀ x y : K, x + y + (y + x) = 0 := by decide
      exact this _ _

/-- So the counts of a single Kempe class are a combination of the counts of whole plane graphs. -/
theorem class_span {G : SimpleGraph V} {S : Finset (V → K)} (hS : Closed G S) {n : ℕ} {p : ℕ → V} (hp : Outer G n p) : count S n p ∈ Submodule.span ℚ {f | Pl n f} :=
  span_pl n ▸ class_sol hS hp

/-! ## Kempe classes -/

open Classical in
/-- `ψ` comes from `φ` by swapping two colors on some chains. -/
def KStep (G : SimpleGraph V) (φ ψ : V → K) : Prop := ∃ c, c ≠ 0 ∧ ∃ s : V → Prop, (∀ u v, (chains G c φ).Adj u v → (s u ↔ s v)) ∧ ψ = swap c s φ

open Classical in
/-- The Kempe class of `φ`. -/
noncomputable def kempeClass (G : SimpleGraph V) (φ : V → K) : Finset (V → K) := univ.filter (Relation.ReflTransGen (KStep G) φ)

theorem ne_shift : ∀ (c x y : K) (s t : Bool), x ≠ y → (alike c x y → s = t) → (if s then x + c else x) ≠ if t then y + c else y := by decide

theorem swap_proper {G : SimpleGraph V} {φ : V → K} (h : ∀ u v, G.Adj u v → φ u ≠ φ v) {c : K} (s : V → Prop) [DecidablePred s] (hs : ∀ u v, (chains G c φ).Adj u v → (s u ↔ s v)) :
    ∀ u v, G.Adj u v → swap c s φ u ≠ swap c s φ v := fun u v e => by
  have := ne_shift c (φ u) (φ v) (decide (s u)) (decide (s v)) (h u v e) fun h => by simpa using hs u v ⟨e, h⟩
  simp only [decide_eq_true_eq] at this
  exact this

theorem class_closed {G : SimpleGraph V} {φ : V → K} (h : ∀ u v, G.Adj u v → φ u ≠ φ v) : Closed G (kempeClass G φ) := by
  classical
  constructor
  · intro ψ hψ
    replace hψ := (mem_filter.1 hψ).2
    induction hψ with
    | refl => exact h
    | tail _ h2 ih => obtain ⟨c, -, s, hs, rfl⟩ := h2; exact swap_proper ih s hs
  · intro ψ hψ c hc s hd hs
    refine mem_filter.2 ⟨mem_univ _, (mem_filter.1 hψ).2.tail ⟨c, hc, s, hs, ?_⟩⟩
    unfold swap; funext v; by_cases h : s v <;> simp [h]

/-- All colorings together are closed as well. -/
theorem all_closed (G : SimpleGraph V) [DecidableRel G.Adj] : Closed G (univ.filter fun φ : V → K => ∀ u v, G.Adj u v → φ u ≠ φ v) :=
  ⟨fun _ h => (mem_filter.1 h).2, fun _ h _ _ s _ hs => mem_filter.2 ⟨mem_univ _, swap_proper (mem_filter.1 h).2 s hs⟩⟩

/-- **Each single Kempe class solves the ring equations at every ring size**, and its counts lie in the space spanned by plane graphs, of dimension `riordan n`. -/
theorem kempe_sol {G : SimpleGraph V} {φ : V → K} (h : ∀ u v, G.Adj u v → φ u ≠ φ v) {n : ℕ} {p : ℕ → V} (hp : Outer G n p) :
    count (kempeClass G φ) n p ∈ Sol n ∧ count (kempeClass G φ) n p ∈ Submodule.span ℚ {f | Pl n f} := ⟨class_sol (class_closed h) hp, class_span (class_closed h) hp⟩

end FCT.Riordan

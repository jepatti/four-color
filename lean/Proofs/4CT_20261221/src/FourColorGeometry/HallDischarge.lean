import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Combinatorics.Hall.Basic

/-!
# Hall's theorem for one-unit discharging (share rule, receiver-choice form)

General finite setting, no planarity: charges `c`, limits `L`, a set `S` of senders each exactly one unit over
its limit, and for each sender a finite set `opt s` of possible receivers (in the four color application: its
neighbours that are forced below their limit). The deficit of `r` is `d r = (L r - c r).toNat`.

* `hall_discharge`: if every non-sender is at or below its limit and every set `T` of senders has `|T| ≤ Σ_{r ∈ opt(T)} d r` (Hall's condition with capacities),
  then each sender can pick a receiver in its `opt` so that after moving the units every vertex is at or below
  its limit, and total charge is unchanged.
* `hall_of_clusters`: Hall's condition only needs checking inside clusters of senders linked by shared options.
* `hall_of_safe_or_pinned`: senders without a safe option may be pinned, if pinned senders never overfill a receiver.
* `hall_of_safe`: a purely local sufficient condition. If every sender has an option `r` that is *safe*, i.e. the
  number of senders that list `r` at all is at most `d r`, Hall's condition holds.
-/

open Finset

variable {V : Type*} [DecidableEq V]

/-- deficit of a vertex: how many units it can still take -/
def deficit (c L : V → ℤ) (r : V) : ℕ := (L r - c r).toNat

/-- final charge after senders in `S` each move one unit to `f s` -/
def after (c : V → ℤ) (S : Finset V) (f : V → V) (v : V) : ℤ :=
  c v - (if v ∈ S then 1 else 0) + ((S.filter fun s => f s = v).card : ℤ)

lemma biUnion_sigma {ι : Type*} (T : Finset ι) (o : ι → Finset V) (g : V → Finset ℕ) :
    T.biUnion (fun s => (o s).sigma fun r => g r) = (T.biUnion o).sigma fun r => g r := by
  ext ⟨r, k⟩; simp only [Finset.mem_sigma, Finset.mem_biUnion]; aesop

theorem hall_discharge (c L : V → ℤ) (S : Finset V) (opt : V → Finset V)
    (hS : ∀ s ∈ S, c s = L s + 1)
    (hbase : ∀ v ∉ S, c v ≤ L v)
    (hrecv : ∀ s ∈ S, ∀ r ∈ opt s, r ∉ S)
    (hall : ∀ T ⊆ S, T.card ≤ ∑ r ∈ T.biUnion opt, deficit c L r) :
    ∃ f : V → V, (∀ s ∈ S, f s ∈ opt s) ∧ (∀ v, after c S f v ≤ L v) := by
  classical
  -- Hall with capacities: receiver r is split into d r copies (r, 0), ..., (r, d r - 1)
  let t : S → Finset (Σ _ : V, ℕ) := fun s => (opt s.1).sigma fun r => range (deficit c L r)
  have hH : ∀ A : Finset S, A.card ≤ (A.biUnion t).card := by
    intro A
    have e : A.biUnion t = (A.map (Function.Embedding.subtype _)).biUnion
        (fun s => (opt s).sigma fun r => range (deficit c L r)) := by
      ext x; simp [t, Finset.mem_biUnion]
    rw [e, biUnion_sigma, card_sigma]
    simpa using hall (A.map (Function.Embedding.subtype _)) (by
      intro x hx; simp at hx; obtain ⟨h, _⟩ := hx; exact h)
  obtain ⟨g, ginj, gmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hH
  refine ⟨fun v => if h : v ∈ S then (g ⟨v, h⟩).1 else v, ?_, ?_⟩
  · intro s hs
    have := gmem ⟨s, hs⟩
    simp only [t, Finset.mem_sigma] at this
    simpa [hs] using this.1
  · intro v
    by_cases hv : v ∈ S
    · -- a sender receives nothing (receivers are never senders) and drops to its limit
      have : (S.filter fun s => (if h : s ∈ S then (g ⟨s, h⟩).1 else s) = v) = ∅ := by
        apply Finset.filter_false_of_mem
        intro s hs heq
        simp only [hs, dite_true] at heq
        have := gmem ⟨s, hs⟩
        simp only [t, Finset.mem_sigma] at this
        exact hrecv s hs _ this.1 (heq ▸ hv)
      simp [after, hv, this, hS v hv]
    · -- a non-sender receives at most deficit-many units: the copies (v, k) used are distinct, k < d v
      have hle : (S.filter fun s => (if h : s ∈ S then (g ⟨s, h⟩).1 else s) = v).card ≤ deficit c L v := by
        let F := S.filter fun s => (if h : s ∈ S then (g ⟨s, h⟩).1 else s) = v
        have hmap : ∀ s ∈ F, (if h : s ∈ S then (g ⟨s, h⟩).2 else 0) ∈ range (deficit c L v) := by
          intro s hsF
          simp only [F, Finset.mem_filter] at hsF
          obtain ⟨hs, heq⟩ := hsF
          simp only [hs, dite_true] at heq ⊢
          have := gmem ⟨s, hs⟩
          simp only [t, Finset.mem_sigma] at this
          rw [← heq]; exact this.2
        have hinj : Set.InjOn (fun s => if h : s ∈ S then (g ⟨s, h⟩).2 else 0) F := by
          intro a ha b hb hab
          simp only [F, Finset.coe_filter, Set.mem_ofPred_eq] at ha hb
          obtain ⟨has, hea⟩ := ha; obtain ⟨hbs, heb⟩ := hb
          simp only [has, hbs, dite_true] at hea heb hab
          have : g ⟨a, has⟩ = g ⟨b, hbs⟩ := Sigma.ext (hea.trans heb.symm) (heq_of_eq hab)
          exact congrArg Subtype.val (ginj this)
        simpa using Finset.card_le_card_of_injOn _ hmap hinj
      have hb := hbase v hv
      simp only [after, hv, ite_false]
      unfold deficit at hle
      omega

/-- local sufficient condition: every sender has a safe option (at most `d r` senders list `r` at all) -/
theorem hall_of_safe (c L : V → ℤ) (S : Finset V) (opt : V → Finset V)
    (safe : ∀ s ∈ S, ∃ r ∈ opt s, (S.filter fun s' => r ∈ opt s').card ≤ deficit c L r) :
    ∀ T ⊆ S, T.card ≤ ∑ r ∈ T.biUnion opt, deficit c L r := by
  classical
  intro T hT
  -- choose a safe option for each sender; group T by the chosen option
  choose! σ hσ hσsafe using safe
  calc T.card = ∑ r ∈ T.image σ, (T.filter fun s => σ s = r).card := card_eq_sum_card_image σ T
    _ ≤ ∑ r ∈ T.image σ, deficit c L r := by
        apply sum_le_sum; intro r hr
        obtain ⟨s0, hs0, rfl⟩ := mem_image.1 hr
        refine le_trans (card_le_card ?_) (hσsafe s0 (hT hs0))
        intro s hs; simp only [mem_filter] at hs ⊢
        exact ⟨hT hs.1, hs.2 ▸ hσ s (hT hs.1)⟩
    _ ≤ ∑ r ∈ T.biUnion opt, deficit c L r := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro r hr; obtain ⟨s, hs, rfl⟩ := mem_image.1 hr
          exact mem_biUnion.2 ⟨s, hs, hσ s (hT hs)⟩
        · intros; exact Nat.zero_le _

/-- clusters: if senders sharing an option always get the same label `κ`, Hall's condition only needs checking
inside each cluster (each label class). -/
theorem hall_of_clusters {ι : Type*} [DecidableEq ι] (c L : V → ℤ) (S : Finset V) (opt : V → Finset V) (κ : V → ι)
    (hκ : ∀ s ∈ S, ∀ s' ∈ S, ∀ r, r ∈ opt s → r ∈ opt s' → κ s = κ s')
    (hloc : ∀ i, ∀ T ⊆ S.filter (fun s => κ s = i), T.card ≤ ∑ r ∈ T.biUnion opt, deficit c L r) :
    ∀ T ⊆ S, T.card ≤ ∑ r ∈ T.biUnion opt, deficit c L r := by
  classical
  intro T hT
  have hpart : T.card = ∑ i ∈ T.image κ, (T.filter fun s => κ s = i).card := card_eq_sum_card_image κ T
  have hU : T.biUnion opt = (T.image κ).biUnion (fun i => (T.filter fun s => κ s = i).biUnion opt) := by
    ext r; simp only [mem_biUnion, mem_image, mem_filter]
    constructor
    · rintro ⟨s, hs, hr⟩; exact ⟨κ s, ⟨s, hs, rfl⟩, s, ⟨hs, rfl⟩, hr⟩
    · rintro ⟨_, _, s, ⟨hs, _⟩, hr⟩; exact ⟨s, hs, hr⟩
  have hdisj : ((T.image κ) : Set ι).PairwiseDisjoint (fun i => (T.filter fun s => κ s = i).biUnion opt) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro r hr hr'
    simp only [mem_biUnion, mem_filter] at hr hr'
    obtain ⟨s, ⟨hs, rfl⟩, h1⟩ := hr; obtain ⟨s', ⟨hs', rfl⟩, h2⟩ := hr'
    exact hij (hκ s (hT hs) s' (hT hs') r h1 h2)
  rw [hpart, hU, sum_biUnion hdisj]
  apply sum_le_sum; intro i _
  apply hloc i
  intro s hs; simp only [mem_filter] at hs ⊢; exact ⟨hT hs.1, hs.2⟩

/-- load of a receiver: how many senders list it at all -/
def load (S : Finset V) (opt : V → Finset V) (r : V) : ℕ := (S.filter fun s => r ∈ opt s).card

/-- safe-or-pinned: every sender either has a safe option (load ≤ deficit), or is *pinned* to an option `π s`;
if pinned senders never overfill a receiver, Hall's condition holds. This is the form the 608 check verifies:
the rule "send to a safe neighbour if there is one, else to your pinned one" is defined from local data. -/
theorem hall_of_safe_or_pinned (c L : V → ℤ) (S : Finset V) (opt : V → Finset V) (π : V → V)
    (hcase : ∀ s ∈ S, (∃ r ∈ opt s, load S opt r ≤ deficit c L r) ∨ π s ∈ opt s)
    (hpin : ∀ r, (S.filter fun s => (¬ ∃ r' ∈ opt s, load S opt r' ≤ deficit c L r') ∧ π s = r).card ≤ deficit c L r) :
    ∀ T ⊆ S, T.card ≤ ∑ r ∈ T.biUnion opt, deficit c L r := by
  classical
  intro T hT
  let σ : V → V := fun s => if h : ∃ r ∈ opt s, load S opt r ≤ deficit c L r then h.choose else π s
  have hσ : ∀ s ∈ S, σ s ∈ opt s := by
    intro s hs; by_cases h : ∃ r ∈ opt s, load S opt r ≤ deficit c L r
    · simp only [σ, h, dite_true]; exact h.choose_spec.1
    · simp only [σ, h, dite_false]; exact (hcase s hs).resolve_left h
  calc T.card = ∑ r ∈ T.image σ, (T.filter fun s => σ s = r).card := card_eq_sum_card_image σ T
    _ ≤ ∑ r ∈ T.image σ, deficit c L r := by
        apply sum_le_sum; intro r _
        by_cases hr : load S opt r ≤ deficit c L r
        · refine le_trans (card_le_card ?_) hr
          intro s hs; simp only [mem_filter] at hs ⊢
          exact ⟨hT hs.1, hs.2 ▸ hσ s (hT hs.1)⟩
        · refine le_trans (card_le_card ?_) (hpin r)
          intro s hs; simp only [mem_filter] at hs ⊢
          refine ⟨hT hs.1, ?_, ?_⟩
          · intro h
            have : σ s = h.choose := by simp only [σ, h, dite_true]
            exact hr (hs.2 ▸ this ▸ h.choose_spec.2)
          · by_cases h : ∃ r ∈ opt s, load S opt r ≤ deficit c L r
            · exact absurd (hs.2 ▸ (by simp only [σ, h, dite_true]; exact h.choose_spec.2 : load S opt (σ s) ≤ deficit c L (σ s))) hr
            · simpa [σ, h] using hs.2
    _ ≤ ∑ r ∈ T.biUnion opt, deficit c L r := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro r hr; obtain ⟨s, hs, rfl⟩ := mem_image.1 hr
          exact mem_biUnion.2 ⟨s, hs, hσ s (hT hs)⟩
        · intros; exact Nat.zero_le _

/-! ## Anti-vacuity and a control -/

/-- the hypotheses can hold: one sender (vertex 0, one over) and one short neighbour (vertex 1) -/
example : ∃ f : Fin 2 → Fin 2, (∀ s ∈ ({0} : Finset (Fin 2)), f s ∈ ({1} : Finset (Fin 2))) ∧
    ∀ v, after (fun v => if v = 0 then 1 else -1) {0} f v ≤ 0 :=
  hall_discharge (fun v => if v = 0 then 1 else -1) (fun _ => 0) {0} (fun _ => {1})
    (by decide) (by decide) (by decide) (by decide)

/-- control: without Hall's condition the conclusion can fail. Two senders, one common option of deficit 1. -/
example : ¬ ∃ f : Fin 3 → Fin 3, (∀ s ∈ ({0, 1} : Finset (Fin 3)), f s ∈ ({2} : Finset (Fin 3))) ∧
    ∀ v, after (fun v => if v = 2 then -1 else 1) {0, 1} f v ≤ 0 := by
  decide

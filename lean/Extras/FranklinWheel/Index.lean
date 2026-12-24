module

public import FranklinWheel.Defs

@[expose] public section

/-!
# Index arithmetic for the Franklin wheel

Plain natural-number bookkeeping: wheel faces `k < n`, their sides `j < wsize n k`, and ring
positions `q < 2n - 2`. Every lemma is closed by `omega` after unfolding.
-/

set_option linter.unusedVariables false

namespace FCT

namespace Map

/-- Next wheel face (cyclically). -/
def nxt (n k : ℕ) : ℕ := if k + 1 = n then 0 else k + 1

/-- Previous wheel face (cyclically). -/
def prv (n k : ℕ) : ℕ := if k = 0 then n - 1 else k - 1

/-- Next ring position (cyclically, ring length `2n - 2`). -/
def rnx (n q : ℕ) : ℕ := if q + 1 = 2 * n - 2 then 0 else q + 1

/-- Wheel face whose side gives ring position `q`. -/
def rI (n q : ℕ) : ℕ := if q < 2 * (n - 2) then q / 2 else n - 2 + (q - 2 * (n - 2))

/-- The side of wheel face `rI n q` giving ring position `q`. -/
def rJ (n q : ℕ) : ℕ := if q < 2 * (n - 2) then 3 + q % 2 else 3

/-- Ring position across side `j` of wheel face `k` (for `2 ≤ j ≤ wsize - 2`). -/
def pos (n k j : ℕ) : ℕ :=
  if k + 1 < n then (if k = 0 then (if j = 2 then 2 * n - 3 else 2 * k + j - 3) else 2 * k + j - 3)
  else 2 * k + j - 4

/-- The one even ring position next to wheel face `k`. -/
def ev (n k : ℕ) : ℕ := if k + 1 = n then 2 * n - 4 else 2 * k

/-- The region index (see `region`) across side `j` of wheel face `k`. -/
def sideReg (n k j : ℕ) : ℕ :=
  if j = 0 then 0 else if j = 1 then 1 + prv n k else if j + 1 = wsize n k then 1 + nxt n k
  else 1 + n + pos n k j

section
variable {n : ℕ}

theorem nxt_lt (hn : 0 < n) {k : ℕ} (hk : k < n) : nxt n k < n := by unfold nxt; split_ifs <;> (try contradiction) <;> omega
theorem prv_lt (hn : 0 < n) {k : ℕ} (hk : k < n) : prv n k < n := by unfold prv; split_ifs <;> (try contradiction) <;> omega
theorem nxt_prv (hn : 0 < n) {k : ℕ} (hk : k < n) : nxt n (prv n k) = k := by
  unfold nxt prv; split_ifs <;> (try contradiction) <;> omega
theorem prv_nxt (hn : 0 < n) {k : ℕ} (hk : k < n) : prv n (nxt n k) = k := by
  by_cases h : k + 1 = n
  · simp only [nxt, h, ite_true, prv]; omega
  · have e : nxt n k = k + 1 := by simp [nxt, h]
    rw [e]; simp [prv]
theorem nxt_eq_mod {k : ℕ} (hk : k < n) : nxt n k = (k + 1) % n := by
  unfold nxt; split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem rnx_lt (hn : 5 ≤ n) {q : ℕ} (hq : q < 2 * n - 2) : rnx n q < 2 * n - 2 := by
  unfold rnx; split_ifs <;> (try contradiction) <;> omega

theorem wsize_cases (k : ℕ) : (k + 2 < n ∧ wsize n k = 6) ∨ (n ≤ k + 2 ∧ wsize n k = 5) := by
  unfold wsize; split_ifs <;> (try contradiction) <;> omega

theorem rIJ (hn : 5 ≤ n) {q : ℕ} (hq : q < 2 * n - 2) :
    rI n q < n ∧ 3 ≤ rJ n q ∧ rJ n q + 2 ≤ wsize n (rI n q) ∧ pos n (rI n q) (rJ n q) = q := by
  have hw := wsize_cases (n := n) (rI n q)
  unfold rI rJ pos at *
  split_ifs at * <;> (try contradiction) <;> omega

theorem pos_rIJ (hn : 5 ≤ n) {k j : ℕ} (hk : k < n) (hj : 3 ≤ j) (hj' : j + 2 ≤ wsize n k) :
    rI n (pos n k j) = k ∧ rJ n (pos n k j) = j ∧ pos n k j < 2 * n - 2 := by
  have hw := wsize_cases (n := n) k
  unfold rI rJ pos at *
  split_ifs at * <;> (try contradiction) <;> omega

theorem pos_lt (hn : 5 ≤ n) {k j : ℕ} (hk : k < n) (hj : 2 ≤ j) (hj' : j + 2 ≤ wsize n k) :
    pos n k j < 2 * n - 2 := by
  have hw := wsize_cases (n := n) k
  unfold pos at *; split_ifs at * <;> (try contradiction) <;> omega

theorem pos_succ (hn : 5 ≤ n) {k j : ℕ} (hk : k < n) (hj : 2 ≤ j) (hj' : j + 3 ≤ wsize n k) :
    pos n k (j + 1) = rnx n (pos n k j) := by
  have hw := wsize_cases (n := n) k
  unfold rnx pos at *; split_ifs at * <;> (try contradiction) <;> omega

theorem pos_two (hn : 5 ≤ n) {k : ℕ} (hk : k < n) :
    pos n k 2 = pos n (prv n k) (wsize n (prv n k) - 2) := by
  have hw := wsize_cases (n := n) (prv n k)
  unfold pos prv at *; split_ifs at * <;> (try contradiction) <;> omega

/-- The ring step: the wheel side before ring position `q + 1`. -/
theorem ring_step (hn : 5 ≤ n) {q : ℕ} (hq : q < 2 * n - 2) :
    (rJ n (rnx n q) = 4 ∧ rI n q = rI n (rnx n q) ∧ rJ n q = 3) ∨
    (rJ n (rnx n q) = 3 ∧ rI n q = prv n (rI n (rnx n q)) ∧ rJ n q = wsize n (rI n q) - 2) := by
  have hw := wsize_cases (n := n) (rI n q)
  unfold rI rJ rnx prv at *
  split_ifs at * <;> (try contradiction) <;> omega

theorem pos_parity (hn : 5 ≤ n) {k j : ℕ} (hk : k < n) (hj : 2 ≤ j) (hj' : j + 2 ≤ wsize n k) :
    pos n k j % 2 = 1 ∨ pos n k j = ev n k := by
  have hw := wsize_cases (n := n) k
  unfold pos ev at *; split_ifs at * <;> (try contradiction) <;> omega

theorem ev_lt (hn : 5 ≤ n) {k : ℕ} (hk : k < n) : ev n k < 2 * n - 2 ∧ ev n k % 2 = 0 := by
  unfold ev; split_ifs <;> (try contradiction) <;> omega

theorem even_ev (hn : 5 ≤ n) {q : ℕ} (hq : q < 2 * n - 2) (he : q % 2 = 0) :
    ∃ k, k + 1 < n ∧ q = ev n k := ⟨q / 2, by omega, by unfold ev; split_ifs <;> (try contradiction) <;> omega⟩

theorem odd_pos (hn : 5 ≤ n) {q : ℕ} (hq : q < 2 * n - 2) (ho : q % 2 = 1) :
    (∃ i, i % 2 = 0 ∧ i + 2 ≤ n ∧ q = pos n i 2) ∨ (∃ i, i % 2 = 0 ∧ i + 2 < n ∧ q = pos n i 4) := by
  by_cases h : q = 2 * n - 3
  · left; exact ⟨0, rfl, by omega, by unfold pos; split_ifs <;> (try contradiction) <;> omega⟩
  · by_cases hk : (q / 2) % 2 = 0
    · right; exact ⟨q / 2, hk, by omega, by unfold pos; split_ifs <;> (try contradiction) <;> omega⟩
    · left
      have h1 : q / 2 + 2 < n := by omega
      have h2 : (q / 2 + 1) % 2 = 0 := by omega
      refine ⟨q / 2 + 1, h2, by omega, ?_⟩
      unfold pos; split_ifs <;> (try contradiction) <;> omega

theorem pos_odd_unique (hn : 5 ≤ n) {i j i' j' : ℕ} (hi : i % 2 = 0) (hi' : i' % 2 = 0)
    (hin : i + 2 ≤ n) (hin' : i' + 2 ≤ n) (hj : 2 ≤ j) (hj2 : j + 2 ≤ wsize n i)
    (hj' : 2 ≤ j') (hj2' : j' + 2 ≤ wsize n i') (ho : pos n i j % 2 = 1)
    (h : pos n i j = pos n i' j') : i = i' ∧ j = j' := by
  have hw := wsize_cases (n := n) i
  have hw' := wsize_cases (n := n) i'
  unfold pos at *; split_ifs at * <;> (try contradiction) <;> omega

theorem pos_ev_two (hn : 5 ≤ n) : pos n (n - 1) 2 = ev n (n - 1) := by
  unfold pos ev; split_ifs <;> (try contradiction) <;> omega

theorem rnx_inj (hn : 5 ≤ n) {p p' : ℕ} (hp : p < 2 * n - 2) (hp' : p' < 2 * n - 2)
    (h : rnx n p = rnx n p') : p = p' := by
  unfold rnx at h; split_ifs at h <;> omega

theorem rnx_rnx (hn : 5 ≤ n) {p : ℕ} (hp : p < 2 * n - 2) : rnx n (rnx n p) ≠ p := by
  unfold rnx; split_ifs <;> omega

theorem rnx_parity (hn : 5 ≤ n) {p : ℕ} (hp : p < 2 * n - 2) : rnx n p % 2 ≠ p % 2 := by
  unfold rnx; split_ifs <;> omega

theorem sideReg_ring (hn : 5 ≤ n) {k j q : ℕ} (hk : k < n) (hj : j < wsize n k)
    (h : sideReg n k j = 1 + n + q) : 2 ≤ j ∧ j + 2 ≤ wsize n k ∧ pos n k j = q := by
  have h1 := prv_lt (by omega : 0 < n) hk
  have h2 := nxt_lt (by omega : 0 < n) hk
  unfold sideReg at h; split_ifs at h <;> omega

theorem sideReg_of_ring {k j : ℕ} (hj : 2 ≤ j) (hj' : j + 2 ≤ wsize n k) :
    sideReg n k j = 1 + n + pos n k j := by
  unfold sideReg; split_ifs <;> omega

theorem sideReg_w (hn : 5 ≤ n) {k j i : ℕ} (hk : k < n) (hj : j < wsize n k) (hi : i < n)
    (h : sideReg n k j = 1 + i) : (j = 1 ∧ i = prv n k) ∨ (j + 1 = wsize n k ∧ i = nxt n k) := by
  unfold sideReg at h; split_ifs at h <;> omega

theorem sideReg_hub {k j : ℕ} (h : sideReg n k j = 0) : j = 0 := by
  unfold sideReg at h; split_ifs at h <;> omega

/-- Previous ring position. -/
def rpv (n q : ℕ) : ℕ := if q = 0 then 2 * n - 3 else q - 1

theorem rpv_lt (hn : 5 ≤ n) {q : ℕ} (hq : q < 2 * n - 2) : rpv n q < 2 * n - 2 := by
  unfold rpv; split_ifs <;> omega

theorem rnx_rpv (hn : 5 ≤ n) {q : ℕ} (hq : q < 2 * n - 2) : rnx n (rpv n q) = q := by
  unfold rpv rnx; split_ifs <;> (try contradiction) <;> omega

theorem rnx_eq_mod (hn : 5 ≤ n) {q : ℕ} (hq : q < 2 * n - 2) : (q + 1) % (2 * n - 2) = rnx n q := by
  unfold rnx; split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- Regions merged into one face: the hub, the even wheel faces before the two pentagon
positions, and the odd ring faces. -/
def inMReg (n k : ℕ) : Prop :=
  k = 0 ∨ (1 ≤ k ∧ k + 1 ≤ n ∧ (k - 1) % 2 = 0) ∨ (1 + n ≤ k ∧ (k - 1 - n) % 2 = 1)

instance (n k : ℕ) : Decidable (inMReg n k) := by unfold inMReg; infer_instance

theorem sideReg_cases {k j : ℕ} (hj : j < wsize n k) :
    (j = 0 ∧ sideReg n k j = 0) ∨ sideReg n k j = 1 + prv n k ∨ sideReg n k j = 1 + nxt n k ∨
    (2 ≤ j ∧ j + 2 ≤ wsize n k ∧ sideReg n k j = 1 + n + pos n k j) := by
  unfold sideReg; split_ifs <;> omega

theorem pos_last (hn : 5 ≤ n) {k j : ℕ} (hk : k < n) (hj : 2 ≤ j) (hj' : j + 2 ≤ wsize n k) :
    (pos n k j = 2 * n - 3 → k = 0 ∨ k + 1 = n) ∧ (k + 1 = n → pos n k j % 2 = 1 → pos n k j = 2 * n - 3) := by
  have hw := wsize_cases (n := n) k
  unfold pos; split_ifs <;> (try contradiction) <;> omega

end

end Map

end FCT

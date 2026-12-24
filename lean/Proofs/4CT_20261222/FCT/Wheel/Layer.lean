module

public import FCT.Wheel.Engine

@[expose] public section

/-!
# Reading a wheel letter by letter

Patterns are numbers: bit `5u + a` says "size class `a` is excluded at letter `u`". A word `c` gives a
class to every letter and `Fit c K` says that `K` excludes none of them. `search` reads the letters one
after another. `search_sound`: if it answers true, every word that fits no forbidden pattern has at least
`M` receiving patterns excluded or sending patterns fitting.
-/
namespace FCT.Wheel
open FCT.LD

def Fit (c : ℕ → ℕ) (K : ℕ) : Prop := ∀ u, K.testBit (5 * u + c u) = false

/-- popcount with `K` blocks of 248 bits -/
noncomputable def pop (K x : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun k _ => Nat.rec (motive := fun _ => ℕ) (pc8 x) (fun _ _ => popF K x) k) K

theorem pop_eq {K x : ℕ} (h : x < 2 ^ (248 * K)) : pop K x = pcS x := by
  rcases K with _ | _ | k
  · simp at h; subst h; simp [pop, pcS_zero]
  · exact pc8_eq (by simpa using h)
  · rw [← popF_eq _ _ h]; rfl

/-- the tables of one letter: for each class the receiving patterns it excludes and all patterns except the
others it excludes; then the forbidden patterns settled here, the masks for the two counts, the unsettled ones -/
structure Tab where
  ks : List (ℕ × ℕ)
  lc : ℕ
  pl : ℕ
  lp : ℕ
  nl : ℕ

/-- give the letter each of its classes -/
noncomputable def next (M K : ℕ) (v : Tab) (S d : ℕ) (out : Q) : Q :=
  List.rec (motive := fun _ => Q → Q) (fun o => o)
    (fun k _ ih o => ih ((fun S1 => Bool.rec (motive := fun _ => Q) o
      (Bool.rec (motive := fun _ => Q) (.cons (Nat.land S1 v.nl) (Nat.add d (pop K (Nat.land S1 v.lp))) o) o
        (Nat.ble M (Nat.add d (pop K (Nat.land S1 v.pl)))))
      (Nat.beq (Nat.land S1 v.lc) 0)) (Nat.land (Nat.lor S k.1) k.2))) v.ks out

noncomputable def layer (M K : ℕ) (v : Tab) (q : Q) : Q → Q :=
  Q.rec (motive := fun _ => Q → Q) (fun o => o) (fun S d _ ih o => ih (next M K v S d o)) q

noncomputable def search (W M K : ℕ) (vs : List Tab) : Q → Bool :=
  List.rec (motive := fun _ => Q → Bool)
    (fun q => Q.rec (motive := fun _ => Bool) true (fun _ _ _ _ => false) q)
    (fun v _ ih q => Q.rec (motive := fun _ => Bool) true (fun _ _ _ _ => ih (thin W (layer M K v q .nil))) q) vs

/-! ### one step -/

/-- what the tables of a letter say, bit by bit; `ex a i`: pattern `i` excludes class `a`; `last i`: settled here -/
structure TabOK (W np m : ℕ) (v : Tab) (ex : ℕ → ℕ → Bool) (last : ℕ → Bool) : Prop where
  ks : ∀ a < 5, ∃ k ∈ v.ks, ∀ i, k.1.testBit i = (decide (i < np) && ex a i) ∧
    k.2.testBit i = (decide (i < W) && !(decide (np ≤ i) && ex a i))
  lc : ∀ i, v.lc.testBit i = (decide (m ≤ i) && decide (i < W) && last i)
  pl : ∀ i, v.pl.testBit i = (decide (i < np) || (decide (i < m) && last i))
  lp : ∀ i, v.lp.testBit i = (decide (i < m) && last i)
  nl : ∀ i, v.nl.testBit i = (decide (i < W) && !last i)

theorem Q.Mem.step {q : Q} {M K : ℕ} {v : Tab} {S0 d0 : ℕ} {S d : ℕ} (h : q.Mem S d) : (next M K v S0 d0 q).Mem S d := by
  unfold next
  induction v.ks generalizing q with
  | nil => exact h
  | cons k ks ih =>
    apply ih
    show Q.Mem S d (Bool.rec _ (Bool.rec _ _ _) _)
    cases Nat.beq (Nat.land (Nat.land (Nat.lor S0 k.1) k.2) v.lc) 0
    · exact h
    · cases Nat.ble M (Nat.add d0 (pop K (Nat.land (Nat.land (Nat.lor S0 k.1) k.2) v.pl)))
      · exact Or.inr h
      · exact h

/-- every class either meets a settled forbidden pattern, or reaches the bound, or its successor is kept -/
theorem next_mem {M K : ℕ} {v : Tab} {S d : ℕ} {k : ℕ × ℕ} (hk : k ∈ v.ks) (q : Q) :
    (S ||| k.1) &&& k.2 &&& v.lc ≠ 0 ∨ M ≤ d + pop K ((S ||| k.1) &&& k.2 &&& v.pl) ∨
    (next M K v S d q).Mem ((S ||| k.1) &&& k.2 &&& v.nl) (d + pop K ((S ||| k.1) &&& k.2 &&& v.lp)) := by
  have key : ∀ (ks : List (ℕ × ℕ)) (q : Q), (∀ k' ∈ ks, k' ∈ ks) → k ∈ ks →
      (S ||| k.1) &&& k.2 &&& v.lc ≠ 0 ∨ M ≤ d + pop K ((S ||| k.1) &&& k.2 &&& v.pl) ∨
      (next M K { v with ks := ks } S d q).Mem ((S ||| k.1) &&& k.2 &&& v.nl) (d + pop K ((S ||| k.1) &&& k.2 &&& v.lp)) := by
    intro ks
    induction ks with
    | nil => intro q _ h; simp at h
    | cons k' ks ih =>
      intro q _ h
      rcases List.mem_cons.mp h with rfl | h
      · by_cases h1 : (S ||| k.1) &&& k.2 &&& v.lc = 0
        · by_cases h2 : M ≤ d + pop K ((S ||| k.1) &&& k.2 &&& v.pl)
          · exact Or.inr (Or.inl h2)
          · right; right
            show Q.Mem _ _ (next M K { v with ks := ks } S d (Bool.rec _ (Bool.rec _ _ (Nat.ble M (d + pop K ((S ||| k.1) &&& k.2 &&& v.pl))))
              (Nat.beq ((S ||| k.1) &&& k.2 &&& v.lc) 0)))
            have b1 : Nat.beq ((S ||| k.1) &&& k.2 &&& v.lc) 0 = true := by rw [h1]; rfl
            have b2 : Nat.ble M (d + pop K ((S ||| k.1) &&& k.2 &&& v.pl)) = false := by
              rw [← Bool.not_eq_true, Nat.ble_eq]; exact h2
            rw [b1, b2]
            exact Q.Mem.step (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl h1
      · exact ih _ (fun _ h => h) h
  exact key v.ks q (fun _ h => h) hk

theorem layer_mono {M K : ℕ} {v : Tab} {S d : ℕ} : ∀ (q o : Q), o.Mem S d → (layer M K v q o).Mem S d
  | .nil, _, h => h
  | .cons _ _ q, _, h => layer_mono q _ h.step

theorem layer_mem {M K : ℕ} {v : Tab} {S d : ℕ} {k : ℕ × ℕ} (hk : k ∈ v.ks) : ∀ (q o : Q), q.Mem S d →
    (S ||| k.1) &&& k.2 &&& v.lc ≠ 0 ∨ M ≤ d + pop K ((S ||| k.1) &&& k.2 &&& v.pl) ∨
    (layer M K v q o).Mem ((S ||| k.1) &&& k.2 &&& v.nl) (d + pop K ((S ||| k.1) &&& k.2 &&& v.lp))
  | .nil, _, h => h.elim
  | .cons S' d' q, o, h => by
    rcases h with ⟨rfl, rfl⟩ | h
    · rcases next_mem (M := M) (K := K) hk o with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (layer_mono q _ h))
    · exact layer_mem hk q _ h

/-- all members of a layer come from a step -/
theorem next_small {W M K : ℕ} {v : Tab} {S d : ℕ} (hM : M ≤ 1024) (hnl : v.nl < 2 ^ W)
    (hp : ∀ x, pop K (x &&& v.lp) ≤ pop K (x &&& v.pl)) : ∀ q : Q, q.Small W → (next M K v S d q).Small W := by
  unfold next
  induction v.ks with
  | nil => exact fun q h => h
  | cons k ks ih =>
    intro q h
    apply ih
    show Q.Small W (Bool.rec _ (Bool.rec _ _ (Nat.ble M (d + pop K ((S ||| k.1) &&& k.2 &&& v.pl)))) (Nat.beq ((S ||| k.1) &&& k.2 &&& v.lc) 0))
    cases Nat.beq ((S ||| k.1) &&& k.2 &&& v.lc) 0
    · exact h
    · cases h2 : Nat.ble M (d + pop K ((S ||| k.1) &&& k.2 &&& v.pl))
      · rintro S' d' (⟨rfl, rfl⟩ | h')
        · have h3 : ¬ M ≤ d + pop K ((S ||| k.1) &&& k.2 &&& v.pl) := by rw [← Nat.ble_eq, h2]; simp
          have := hp ((S ||| k.1) &&& k.2)
          exact ⟨Nat.and_lt_two_pow _ hnl, by show d + pop K ((S ||| k.1) &&& k.2 &&& v.lp) < 1024; omega⟩
        · exact h S' d' h'
      · exact h

theorem layer_small {W M K : ℕ} {v : Tab} (hM : M ≤ 1024) (hnl : v.nl < 2 ^ W)
    (hp : ∀ x, pop K (x &&& v.lp) ≤ pop K (x &&& v.pl)) : ∀ q o : Q, o.Small W → (layer M K v q o).Small W
  | .nil, _, h => h
  | .cons _ _ q, _, h => layer_small hM hnl hp q _ (next_small hM hnl hp _ h)
end FCT.Wheel

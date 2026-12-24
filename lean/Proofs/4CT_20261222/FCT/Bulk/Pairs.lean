module

public import FCT.Bulk.Round
public import FCT.Bulk.Link

@[expose] public section

/-!
# Kempe chains as pairs of ring edges

Chains for one color pair join the ring edges of the other two colors in non-crossing pairs, and swapping a chain changes just the two
edges it joins. So instead of the class generators `gensOf` of a labeling, the checker may use the pairs, if each pair is a combination of
the class generators. All labelings share one search tree `Pt`, whose paths are the lists of pairs.
-/

namespace FCT.Bulk

open Dred (flipL)

/-! ### Generators as bit masks -/

/-- The edges a generator toggles, as a bit mask -/
def msk : List ℕ → ℕ
  | [] => 0
  | s :: T => Nat.xor (msk T) (2 ^ s)

theorem testBit_msk (s : ℕ) : ∀ T, (msk T).testBit s = decide (T.count s % 2 = 1)
  | [] => by simp [msk]
  | t :: T => by
    change (msk T ^^^ 2 ^ t).testBit s = _
    rw [Nat.testBit_xor, testBit_msk s T, Nat.testBit_two_pow, List.count_cons]
    have ha := Nat.mod_two_eq_zero_or_one (T.count s)
    by_cases e : t = s
    · subst e
      rcases ha with ha | ha <;> simp [ha, Nat.add_mod]
    · simp [e]

theorem msk_append (T U : List ℕ) : msk (T ++ U) = msk T ^^^ msk U := by
  apply Nat.eq_of_testBit_eq
  intro s
  rw [Nat.testBit_xor, testBit_msk, testBit_msk, testBit_msk, List.count_append]
  rcases Nat.mod_two_eq_zero_or_one (T.count s) with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one (U.count s) with b | b <;> simp [Nat.add_mod, a, b]

theorem gW_msk {n j i : ℕ} {T U : List ℕ} (h : msk T = msk U) (hi : i < 3 ^ n) : gW n j T i = gW n j U i := by
  apply eq_of_digits n _ _ (gW_lt T hi) (gW_lt U hi)
  intro q hq
  have e := congrArg (fun x => x.testBit (cnt i q + 1)) h
  simp only [testBit_msk, decide_eq_decide] at e
  rw [digit_gW hq, digit_gW hq]
  simp only [e]

theorem gW_append {n j i : ℕ} (U : List ℕ) : ∀ T, gW n j (T ++ U) i = gW n j T (gW n j U i)
  | [] => rfl
  | s :: T => by simp only [List.cons_append, gW, gW_append U T]

/-- The masks of all combinations of generators -/
def span : List (List ℕ) → List ℕ
  | [] => [0]
  | T :: G => span G ++ (span G).map (Nat.xor (msk T))

theorem mem_span_cons {T : List ℕ} {G : List (List ℕ)} {x : ℕ} :
    x ∈ span (T :: G) ↔ x ∈ span G ∨ msk T ^^^ x ∈ span G := by
  simp only [span, List.mem_append, List.mem_map]
  apply or_congr_right
  constructor
  · rintro ⟨a, ha, rfl⟩
    change msk T ^^^ (msk T ^^^ a) ∈ _
    rwa [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · intro h
    refine ⟨_, h, ?_⟩
    change msk T ^^^ (msk T ^^^ x) = x
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- What toggles like a combination of flips is a flip. -/
theorem flips_span {n : ℕ} {v : List ℕ} (hr : RingVec n v) {B : ℕ → ℕ → Prop} : ∀ {G : List (List ℕ)}, (∀ T ∈ G, Flips n v B T) →
    ∀ {T : List ℕ}, msk T ∈ span G → Flips n v B T
  | [], _, T, h => ⟨fun _ => false, fun _ _ _ _ _ => rfl, fun S _ => by
      simp only [span, List.mem_singleton] at h
      rw [gW_msk (U := []) h (dI_flip_lt hr S)]
      simp only [gW, Bool.xor_false]⟩
  | T0 :: G, hG, T, h => by
    have ih : ∀ {T}, msk T ∈ span G → Flips n v B T := flips_span hr fun T hT => hG T (List.mem_cons_of_mem _ hT)
    rcases mem_span_cons.1 h with h | h
    · exact ih h
    · rw [← msk_append] at h
      obtain ⟨R1, h1, e1⟩ := ih h
      obtain ⟨R0, h0, e0⟩ := hG T0 List.mem_cons_self
      refine ⟨fun p => R1 p ^^ R0 p, h1.xor h0, fun S hS => ?_⟩
      have e : msk T = msk (T0 ++ (T0 ++ T)) := by rw [msk_append, msk_append, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [gW_msk e (dI_flip_lt hr S), gW_append, e1 S hS, e0 _ (hS.xor h1)]
      simp only [Bool.xor_assoc]

/-- The words reached by toggling lists of edges that are flips -/
theorem RW_flips {n : ℕ} {v : List ℕ} {B : ℕ → ℕ → Prop} : ∀ {G : List (List ℕ)}, (∀ T ∈ G, Flips n v B T) → ∀ {S}, IsUnion v B S →
    ∀ {i'}, RW n (cnt (dI v n) n) G (dI (flipL v 1 S) n) i' → ∃ S', IsUnion v B S' ∧ i' = dI (flipL v 1 S') n
  | [], _, S, hS, _, h => ⟨S, hS, h⟩
  | T :: G, hG, S, hS, i', h => by
    have ih : ∀ {S}, IsUnion v B S → ∀ {i'}, RW n (cnt (dI v n) n) G (dI (flipL v 1 S) n) i' → ∃ S', IsUnion v B S' ∧ i' = dI (flipL v 1 S') n :=
      RW_flips fun T hT => hG T (List.mem_cons_of_mem _ hT)
    rcases h with h | h
    · exact ih hS h
    · obtain ⟨R, hR, e⟩ := hG T List.mem_cons_self
      rw [e S hS] at h
      exact ih (hS.xor hR) h

/-! ### The tree of pairs -/

/-- A search tree: take the pair `a, b` and go on in `c`, or skip to the next choice `s`. -/
inductive Pt
  | nil
  | leaf
  | node (a b : ℕ) (c s : Pt)

/-- The lists of pairs of a tree -/
def Pt.paths : Pt → List (List (List ℕ))
  | nil => []
  | leaf => [[]]
  | node a b c s => c.paths.map ([a, b] :: ·) ++ s.paths

/-- A set of numbers as a bit set -/
def bits : List ℕ → ℕ
  | [] => 0
  | x :: L => Nat.lor (bits L) (2 ^ x)

theorem testBit_bits {x : ℕ} : ∀ {L : List ℕ}, (bits L).testBit x = true → x ∈ L
  | [], h => by simp [bits] at h
  | y :: L, h => by
    change (bits L ||| 2 ^ y).testBit x = true at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (testBit_bits h)
    · exact h ▸ List.mem_cons_self

/-- Some path of the tree has all its pairs in the set `L` of masks. -/
def Pt.cov (L : ℕ) : Pt → Bool
  | nil => false
  | leaf => true
  | node a b c s => match Nat.testBit L (Nat.xor (2 ^ b) (2 ^ a)) with
    | true => match c.cov L with
      | true => true
      | false => s.cov L
    | false => s.cov L

theorem Pt.cov_spec {L : List ℕ} : ∀ {t : Pt}, t.cov (bits L) = true → ∃ G ∈ t.paths, ∀ T ∈ G, msk T ∈ L
  | nil, h => by simp [cov] at h
  | leaf, _ => ⟨[], by simp [paths], by simp⟩
  | node a b c s, h => by
    have hs : s.cov (bits L) = true → ∃ G ∈ (node a b c s).paths, ∀ T ∈ G, msk T ∈ L := fun h => by
      obtain ⟨G, hG, h⟩ := cov_spec h
      exact ⟨G, List.mem_append_right _ hG, h⟩
    simp only [cov] at h
    split at h
    · rename_i h1
      split at h
      · rename_i h2
        obtain ⟨G, hG, h3⟩ := cov_spec h2
        refine ⟨[a, b] :: G, List.mem_append_left _ (List.mem_map_of_mem hG), ?_⟩
        intro T hT
        rcases List.mem_cons.1 hT with rfl | hT
        · have e : msk [a, b] = Nat.xor (2 ^ b) (2 ^ a) := by
            change (0 ^^^ 2 ^ b) ^^^ 2 ^ a = 2 ^ b ^^^ 2 ^ a
            rw [Nat.zero_xor]
          rw [e]; exact testBit_bits h1
        · exact h3 T hT
      · exact hs h
    · exact hs h

/-- The tree serves every labeling of `2 m` runs. -/
def covAll (m : ℕ) (t : Pt) : Bool := (ncAux m).all fun l => t.cov (bits (span (gensOf m l)))

/-- Every admissible partition has a path of the tree whose pairs are flips. -/
theorem pairs_flip {pt : ℕ → Pt} {n : ℕ} (h : ∀ j ≤ n, covAll (mOf j) (pt (mOf j)) = true) {v : List ℕ} (hr : RingVec n v)
    {B : ℕ → ℕ → Prop} (hA : Dred.Adm v 1 B) : ∃ G ∈ (pt (mOf (cnt (dI v n) n))).paths, ∀ T ∈ G, Flips n v B T := by
  obtain ⟨l, hl, hf⟩ := gens_flip hr hA
  obtain ⟨G, hG, hs⟩ := Pt.cov_spec (List.all_eq_true.1 (h _ (cnt_le _ n)) l hl)
  exact ⟨G, hG, fun T hT => flips_span hr hf (hs T hT)⟩

theorem kone_pairs {pt : ℕ → Pt} {n : ℕ} (h : ∀ j ≤ n, covAll (mOf j) (pt (mOf j)) = true) {Λ : List ℕ → Prop}
    (hK : Dred.KClosed Λ) (hΛ : ∀ v, Λ v → RingVec n v) : KOne (fun m => (pt m).paths) n (wordsOf n Λ) := by
  rintro _ ⟨v, hv, rfl⟩ -
  obtain ⟨B, hA, hcl⟩ := hK v hv 1 le_rfl (by norm_num)
  obtain ⟨G, hG, hf⟩ := pairs_flip h (hΛ v hv) hA
  refine ⟨G, hG, fun i' hi' => ?_⟩
  obtain ⟨S, hS, rfl⟩ := RW_flips hf (S := fun _ => false) (fun _ _ _ _ _ => rfl) (by rwa [dI_flip_none (hΛ v hv)])
  exact ⟨_, hcl S hS, rfl⟩

end FCT.Bulk

import FourColorGeometry.Stromquist2Ext
import FourColorGeometry.ValencyLoweringRot

/-!
# Stromquist's 2-extension theorem, part 2: chains from the Pentagon

* `DRed m P`: every ring trace of length `m` is in the Kempe co-closure of `P`.
* D-reducibility is invariant under rotating the ring (`dred_rotSet`, `dred_of_rotSet`).
* The Pentagon (one vertex inside a 5-ring) is not D-reducible: the traces using all
  four colors form a Kempe-closed set (Stromquist's `W_P`) missing every
  extendable trace (`pent_not_dred`).
* Hence every configuration built from the Pentagon by 2-extensions, at any ring
  positions, is D-irreducible (`chain_not_dred`).  The n−4 fan (hub of valence `n`
  joined to `n − 4` consecutive fives) is such a chain (`fan4_not_dred`).
-/

namespace FourColor
namespace Stromquist

open Color ValencyLowering

def DRed (m : ℕ) (P : List Color → Prop) : Prop := ∀ κ, AllTr m κ → KempeCoclosure P κ

def rotSet (j : ℕ) (P : List Color → Prop) : List Color → Prop :=
  fun t => ∃ s, P s ∧ t = s.rotate j

theorem stromquist_two_extension' (P : List Color → Prop) (n : ℕ) :
    DRed (n + 2) P ↔ DRed (n + 3) (ext2 P) := stromquist_two_extension P n

theorem coclosure_restrict {P : List Color → Prop} {κ : List Color}
    (h : KempeCoclosure P κ) : KempeCoclosure (fun t => P t ∧ t.length = κ.length) κ := by
  intro P' hP' hκ
  have hcl : KempeClosed (fun t => P' t ∧ t.length = κ.length) := by
    intro x ⟨hx, hl⟩
    obtain ⟨hp, w, hm, hall⟩ := hP' x hx
    refine ⟨fun g => ⟨hp g, by simpa using hl⟩, w, hm, fun y hy => ⟨hall y hy, ?_⟩⟩
    rw [length_of_matchg _ _ _ hy, ← length_of_matchg _ _ _ hm, hl]
  obtain ⟨t, ht, ht', hl⟩ := h _ hcl ⟨hκ, rfl⟩
  exact ⟨t, ⟨ht, hl⟩, ht'⟩

theorem dred_rotSet (j : ℕ) {m : ℕ} {P : List Color → Prop} (h : DRed m P) :
    DRed m (rotSet j P) := by
  intro κ hκ
  set N := κ.length
  have hκ' : AllTr m (κ.rotate (N - j % N)) := by
    obtain ⟨h1, h2, h3⟩ := hκ
    refine ⟨by simp [h1], fun c hc => h2 c ((List.mem_rotate).mp hc), ?_⟩
    rw [(List.rotate_perm κ _).sum_eq]; exact h3
  have hc := coclosure_rotate j (h _ hκ')
  rw [rotate_back' κ j] at hc
  exact hc

theorem dred_of_rotSet (j : ℕ) {m : ℕ} {P : List Color → Prop} (h : DRed m (rotSet j P)) :
    DRed m P := by
  intro κ hκ
  have h3 := coclosure_restrict (dred_rotSet (m - j % m) h κ hκ)
  refine coclosure_mono ?_ h3
  rintro t ⟨⟨s, ⟨s', hs', rfl⟩, rfl⟩, hl⟩
  have hs'l : s'.length = m := by simpa [hκ.1] using hl
  have := rotate_back s' j
  rw [hs'l] at this
  rw [this]; exact hs'

/-! ### The Pentagon -/

/-- Offsets of the ring colors from the first one. -/
def offs5 (e1 e2 e3 e4 : Color) : List Color := [0, e1, e1 + e2, e1 + e2 + e3, e1 + e2 + e3 + e4]

/-- Ring traces of the Pentagon that extend: proper, at most three colors. -/
def pentB : List Color → Bool
  | [e1, e2, e3, e4, e5] =>
    decide (e1 ≠ 0 ∧ e2 ≠ 0 ∧ e3 ≠ 0 ∧ e4 ≠ 0 ∧ e5 ≠ 0 ∧ e1 + e2 + e3 + e4 + e5 = 0) &&
      [(0 : Color), .c1, .c2, .c3].any (fun c => decide (c ∉ offs5 e1 e2 e3 e4))
  | _ => false

def pent (κ : List Color) : Prop := pentB κ = true

/-- Stromquist's `W_P`: proper ring colorings using all four colors. -/
def wpB : List Color → Bool
  | [e1, e2, e3, e4, e5] =>
    decide (e1 ≠ 0 ∧ e2 ≠ 0 ∧ e3 ≠ 0 ∧ e4 ≠ 0 ∧ e5 ≠ 0 ∧ e1 + e2 + e3 + e4 + e5 = 0) &&
      [(0 : Color), .c1, .c2, .c3].all (fun c => decide (c ∈ offs5 e1 e2 e3 e4))
  | _ => false

def wpTable : List (List Color × Chromogram) :=
  Gen.wpTable

def wpCheck : Bool :=
  (words 5).all (fun κ => !wpB κ || (match wpTable.lookup κ with
    | none => false
    | some w => matchg [] κ w && (words 5).all (fun κ' => !matchg [] κ' w || wpB κ')))

theorem wpCheck_true : wpCheck = true := by decide +kernel

theorem wpB_shape (κ : List Color) (h : wpB κ = true) :
    ∃ e1 e2 e3 e4 e5, κ = [e1, e2, e3, e4, e5] := by
  rcases κ with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, _ | ⟨e6, κ⟩⟩⟩⟩⟩⟩ <;>
    simp [wpB] at h
  exact ⟨e1, e2, e3, e4, e5, rfl⟩

theorem wpB_perm : ∀ (g : EdgePerm) (e1 e2 e3 e4 e5 : Color),
    wpB [g e1, g e2, g e3, g e4, g e5] = wpB [e1, e2, e3, e4, e5] := by decide +kernel

theorem wpB_nz : ∀ e1 e2 e3 e4 e5 : Color, wpB [e1, e2, e3, e4, e5] = true →
    ∀ c ∈ [e1, e2, e3, e4, e5], c ≠ 0 := by
  intro e1 e2 e3 e4 e5 h
  simp only [wpB, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro c (rfl | rfl | rfl | rfl | rfl) <;> tauto

theorem wp_closed : KempeClosed (fun κ => wpB κ = true) := by
  intro κ hκ
  obtain ⟨e1, e2, e3, e4, e5, rfl⟩ := wpB_shape κ hκ
  refine ⟨fun g => by simpa [wpB_perm] using hκ, ?_⟩
  have hc := wpCheck_true
  simp only [wpCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
  rcases hc _ (mem_words 5 _ rfl (wpB_nz _ _ _ _ _ hκ)) with h | h
  · rw [hκ] at h; simp at h
  cases hl : wpTable.lookup [e1, e2, e3, e4, e5] with
  | none => rw [hl] at h; simp at h
  | some w =>
    rw [hl] at h
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hm, hall⟩ := h
    refine ⟨w, hm, fun κ' hκ' => ?_⟩
    have hlen : κ'.length = 5 := by
      rw [length_of_matchg _ _ _ hκ', ← length_of_matchg _ _ _ hm]; rfl
    rcases hall κ' (mem_words 5 κ' hlen
      (fun c hc h0 => matchg_notMem_zero κ' [] w hκ' (h0 ▸ hc))) with h' | h'
    · rw [hκ'] at h'; simp at h'
    · exact h'

theorem pent_wp_disjoint : ∀ e1 e2 e3 e4 e5 : Color,
    ¬ (pentB [e1, e2, e3, e4, e5] = true ∧ wpB [e1, e2, e3, e4, e5] = true) := by
  decide +kernel

/-- **The Pentagon is not D-reducible** (Stromquist's `W_P` is a complementary open set). -/
theorem pent_not_dred : ¬ DRed 5 pent := by
  intro h
  have hκ : AllTr 5 [.c1, .c2, .c1, .c3, .c1] := by
    refine ⟨rfl, by decide, by decide⟩
  obtain ⟨κ', hp, hw⟩ := h _ hκ _ wp_closed (by decide)
  obtain ⟨e1, e2, e3, e4, e5, rfl⟩ := wpB_shape κ' hw
  exact pent_wp_disjoint e1 e2 e3 e4 e5 ⟨hp, hw⟩

/-! ### Chains of 2-extensions -/

/-- Ring traces of the configuration built from the Pentagon by 2-extensions; the list
is read last step first, and before each step the ring is rotated by the given
amount so that the extension happens at the head. -/
def chain : List ℕ → (List Color → Prop)
  | [] => pent
  | j :: js => ext2 (rotSet j (chain js))

/-- **Every configuration built from the Pentagon by 2-extensions is D-irreducible**
(Stromquist 1975, applications of Thm 2). -/
theorem chain_not_dred : ∀ js : List ℕ, ¬ DRed (js.length + 5) (chain js)
  | [] => pent_not_dred
  | j :: js => by
    intro h
    have e : (j :: js).length + 5 = js.length + 3 + 3 := by simp
    rw [e] at h
    exact chain_not_dred js
      (dred_of_rotSet j ((stromquist_two_extension' (rotSet j (chain js)) (js.length + 3)).mpr h))

/-- The n−4 fan (hub of valence `n` joined to `n − 4` consecutive fives) as a chain:
Pentagon (the first five), then the other fives one at a time, then the hub. -/
def fan4Seq (n : ℕ) : List ℕ :=
  if n ≤ 5 then [4] else (n - 1) :: (List.replicate (n - 6) 0 ++ [4])

def fan4 (n : ℕ) : List Color → Prop := chain (fan4Seq n)

theorem fan4Seq_length (n : ℕ) (hn : 5 ≤ n) : (fan4Seq n).length + 5 = n + 1 := by
  unfold fan4Seq
  split_ifs with h
  · simp; omega
  · simp; omega

/-- **The n−4 fan is not D-reducible, for every hub valence `n ≥ 5`.** -/
theorem fan4_not_dred (n : ℕ) (hn : 5 ≤ n) : ¬ DRed (n + 1) (fan4 n) := by
  have := chain_not_dred (fan4Seq n)
  rwa [fan4Seq_length n hn] at this

end Stromquist
end FourColor

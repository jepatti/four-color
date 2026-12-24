module

public import FCT.Wheel.Hub
public import FCT.Big
public import FCT.Near.Outlet

@[expose] public section

/-!
# Hubs of degree at least 12, with the same search

One search over the letters around a spoke shows that the spoke brings in at most `T`.
-/
namespace FCT.Wheel
open FCT.LD FCT.Cap FCT.Map FCT.Near Finset Function

set_option exponentiation.threshold 300

def goodBig (P : Pat) : Bool := goodP 12 P && Nat.blt (code 0 P) (2 ^ 275)

/-- codes of what the rules ask for when they send into a big hub, and are all letters in range? -/
def bigCodes (rs : List Rule) : List ℕ × Bool :=
  ((bigPats (tabBig rs)).map (code 0), (bigPats (tabBig rs)).all goodBig)

/-- the search; `B`: the codes of the rules; `E`: placements that never fit -/
noncomputable def bigOK (us : List ℕ) (T : ℕ) (B : List ℕ) (E : List Pat) : Bool :=
  Layout 51 us && (E.all goodBig && every (count' us T) 4 B [] (E.map (code 0)))

theorem bigPats_append : ∀ a b : List (Option Cons), bigPats (a ++ b) = bigPats a ++ bigPats b
  | [], _ => rfl
  | none :: a, b => by simp only [List.cons_append, bigPats, bigPats_append a b]
  | some _ :: a, b => by simp only [List.cons_append, bigPats, bigPats_append a b]

theorem big_append {a b : List Rule} {p p' : List ℕ} (h : bigCodes a = (p, true)) (h' : bigCodes b = (p', true)) :
    bigCodes (a ++ b) = (p ++ p', true) := by
  simp only [bigCodes, Prod.mk.injEq] at h h' ⊢
  have e : bigPats (tabBig (a ++ b)) = bigPats (tabBig a) ++ bigPats (tabBig b) := by
    rw [show tabBig (a ++ b) = tabBig a ++ tabBig b from List.map_append, bigPats_append]
  rw [e, List.map_append, List.all_append, h.1, h.2, h'.1, h'.2]; exact ⟨rfl, rfl⟩

theorem big_end {k i : ℕ} {rs : List Rule} (h : Nat.ble rs.length (k * i) = true) : bigCodes (rs.drop (k * i)) = ([], true) := by
  rw [List.drop_eq_nil_of_le (Nat.le_of_ble_eq_true h)]; rfl

/-- pieces of `k` rules, as in `row_step` -/
theorem big_step {k i : ℕ} {rs : List Rule} {p p' : List ℕ} (h : bigCodes ((rs.drop (k * i)).take k) = (p, true))
    (h' : bigCodes (rs.drop (k * (i + 1))) = (p', true)) : bigCodes (rs.drop (k * i)) = (p ++ p', true) := by
  rw [← List.take_append_drop k (rs.drop (k * i)), List.drop_drop]
  exact big_append h h'

theorem bigPats_val : ∀ tb : List (Option Cons), ∀ Q ∈ bigPats tb, Q.1 = 1
  | [], _, h => by simp [bigPats] at h
  | none :: ts, Q, h => bigPats_val ts Q (by simpa [bigPats] using h)
  | some O :: ts, Q, h => by
    simp only [bigPats, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact bigPats_val ts Q h

theorem big_letters {D : Type} [DecidableEq D] [Finite D] {G : Map D} (hG : Good G) {y : D} (hy : 12 ≤ minimalPeriod G.f y) :
    Letters 12 (fun p => letter G y bigA p) := by
  refine ⟨?_, fun p _ => ⟨?_, ?_⟩⟩
  · simp only [letter, door, FCT.Map.cap]; omega
  · simp only [letter, FCT.Map.cap]
    exact le_min (face_ge5 hG.hp hG.hP hG.hb hG.hmin hG.hc hG.hn hG.hnc _) (by norm_num)
  · simp only [letter, FCT.Map.cap]; exact min_le_right _ _

/-- one search bounds what a spoke of a big hub receives -/
theorem big_recv {us : List ℕ} {T : ℕ} {rs : List Rule} {B : List ℕ} {E : List Pat} (hB : bigCodes rs = (B, true))
    (h : bigOK us T B E = true)
    (hE : ∀ P ∈ E, NoFitB P) {D : Type} [DecidableEq D] [Finite D] {G : Map D} (hG : Good G) {y : D} (hy : 12 ≤ minimalPeriod G.f y) :
    lsum (fun p => letter G y bigA p) (bigPats (tabBig rs)) ≤ T := by
  simp only [bigCodes, Prod.mk.injEq, goodBig, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hB
  obtain ⟨rfl, hP⟩ := hB
  simp only [bigOK, goodBig, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨hU, hC, hs⟩ := h
  have hL := big_letters hG hy
  set w := fun p => letter G y bigA p
  have s0 : shift (cw w) 0 = cw w := by funext u; unfold shift; rw [Nat.zero_add]
  have h0 : fits (cw w) (E.map (code 0)) = 0 := by
    unfold fits
    rw [List.countP_eq_zero]
    intro K hK
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hK
    simp only [decide_eq_true_eq]
    rw [fit_code hL (hC Q hQ).1, hE Q hQ D G hG y]; simp
  have := every_ok hU (cw_lt w) 4 0 _ _ _ (fun K hK => by
    rcases List.mem_append.mp hK with h | h
    · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h; exact (hP Q hQ).2
    · obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp (show K ∈ E.map (code 0) from h); exact (hC Q hQ).2) (by rw [s0]; exact h0) hs
  rw [s0, fits_nil, Nat.zero_add] at this
  rw [fits_codes hL 1 _ (fun Q hQ => ⟨(hP Q hQ).1, bigPats_val _ Q hQ⟩), one_mul]
  exact_mod_cast this
end FCT.Wheel

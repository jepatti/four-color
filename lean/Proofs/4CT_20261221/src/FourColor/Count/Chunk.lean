import FourColor.Count.Check

namespace FourColor
namespace Count

open Color

/-! ### Chunking by prefixes

Slicing a long list in the kernel (`drop`) builds the whole prefix; instead every chunk enumerates the
chromograms (or traces) that start with a few given symbols. -/

/-- Stack depth after reading `w` from depth `d`; `none` on underflow. -/
def gdepth : ℕ → Chromogram → Option ℕ
  | d, [] => some d
  | d, .push :: w => gdepth (d + 1) w
  | d, .skip :: w => gdepth d w
  | 0, .pop0 :: _ => none
  | 0, .pop1 :: _ => none
  | d + 1, .pop0 :: w => gdepth d w
  | d + 1, .pop1 :: w => gdepth d w

theorem mem_allGramsAux_iff : ∀ (m d : ℕ) (w : Chromogram),
    w ∈ allGramsAux m d ↔ w.length = m ∧ gdepth d w = some 0 := by
  intro m
  induction m with
  | zero =>
    intro d w
    cases w with
    | nil => by_cases hd : d = 0 <;> simp [allGramsAux, gdepth, hd]
    | cons s w => by_cases hd : d = 0 <;> simp [allGramsAux, hd]
  | succ m ih =>
    intro d w
    cases w with
    | nil =>
      simp only [allGramsAux, List.length_nil]
      constructor
      · intro h
        rcases d with _ | d <;> simp [List.mem_append] at h
      · intro h; omega
    | cons s w =>
      simp only [allGramsAux, List.length_cons, Nat.add_right_cancel_iff]
      rcases d with _ | d <;> cases s <;>
        simp [List.mem_append, List.mem_map, ih, gdepth]

theorem gdepth_append : ∀ (d : ℕ) (p q : Chromogram),
    gdepth d (p ++ q) = (gdepth d p).bind (gdepth · q) := by
  intro d p
  induction p generalizing d with
  | nil => intro q; rfl
  | cons s p ih =>
    intro q
    rcases d with _ | d <;> cases s <;> simp [gdepth, ih]

/-- The chromograms of length `n` that start with `p`. -/
def gramsFrom (n : ℕ) (p : Chromogram) : List Chromogram :=
  match gdepth 0 p with
  | some d => (allGramsAux (n - p.length) d).map (p ++ ·)
  | none => []

theorem mem_gramsFrom {n k : ℕ} {w : Chromogram} (hw : w ∈ allGrams n) (hk : k ≤ n) :
    w ∈ gramsFrom n (w.take k) := by
  rw [allGrams, mem_allGramsAux_iff] at hw
  obtain ⟨hl, hd⟩ := hw
  have hsplit := List.take_append_drop k w
  rw [← hsplit, gdepth_append] at hd
  unfold gramsFrom
  rcases h : gdepth 0 (w.take k) with _ | d
  · rw [h] at hd; simp at hd
  · rw [h] at hd
    simp only [Option.bind_some] at hd
    refine List.mem_map.mpr ⟨w.drop k, (mem_allGramsAux_iff _ _ _).mpr ⟨?_, hd⟩, hsplit⟩
    simp [List.length_drop, List.length_take, hl]; omega

/-- All words of `k` chromogram symbols. -/
def allPrefs : ℕ → List Chromogram
  | 0 => [[]]
  | k + 1 => (allPrefs k).flatMap fun p => [.push :: p, .skip :: p, .pop0 :: p, .pop1 :: p]

theorem mem_allPrefs : ∀ (k : ℕ) (p : Chromogram), p.length = k → p ∈ allPrefs k := by
  intro k
  induction k with
  | zero => intro p hp; cases p <;> simp_all [allPrefs]
  | succ k ih =>
    intro p hp
    cases p with
    | nil => simp at hp
    | cons s p =>
      simp only [allPrefs, List.mem_flatMap]
      refine ⟨p, ih p (by simpa using hp), ?_⟩
      cases s <;> simp

/-- Blocks covering a list: every block passes, every item is in a block. -/
theorem all_of_blocks {α : Type*} [BEq α] [LawfulBEq α] (l : List α) (blocks : List (List α))
    (f : α → Bool) (hcov : l.all (fun x => blocks.any (·.contains x)) = true)
    (h : ∀ b ∈ blocks, b.all f = true) : l.all f = true := by
  rw [List.all_eq_true] at hcov ⊢
  intro x hx
  have := hcov x hx
  rw [List.any_eq_true] at this
  obtain ⟨b, hb, hxb⟩ := this
  exact List.all_eq_true.mp (h b hb) x (List.contains_iff_mem.mp hxb)

theorem orbCheck_of_prefixes {n : ℕ} {T : Ctree} {wt : List Color → ℤ} (k : ℕ) (hk : k ≤ n)
    (h : (allPrefs k).all (fun p => (gramsFrom n p).all (orbPred n T wt)) = true) :
    orbCheck n T wt = true := by
  rw [orbCheck, List.all_eq_true]
  intro w hw
  have hp := List.all_eq_true.mp h (w.take k) (mem_allPrefs k _ (by
    rw [allGrams, mem_allGramsAux_iff] at hw; simp [List.length_take, hw.1, hk]))
  exact List.all_eq_true.mp hp w (mem_gramsFrom hw hk)

theorem mem_allT_iff : ∀ (n : ℕ) (x : List Color), x ∈ allT n ↔ x.length = n ∧ ∀ c ∈ x, c ≠ c0 := by
  intro n x
  constructor
  · intro hx
    induction n generalizing x with
    | zero => simp [allT] at hx; subst hx; simp
    | succ n ih =>
      simp only [allT, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
      obtain ⟨l, hl, hx⟩ := hx
      obtain ⟨h1, h2⟩ := ih l hl
      rcases hx with rfl | rfl | rfl <;> simp_all
  · rintro ⟨h1, h2⟩; exact mem_allT n x h1 h2

/-- The traces of length `n` over `c1..c3` that start with `p`. -/
def tracesFrom (n : ℕ) (p : List Color) : List (List Color) := (allT (n - p.length)).map (p ++ ·)

theorem clsCheck_of_prefixes {n : ℕ} {T cct : Ctree} {wt : List Color → ℤ} (k : ℕ) (hk : k ≤ n - 1)
    (h : (allT k).all (fun p => (tracesFrom (n - 1) p).all (clsPred T cct wt)) = true) :
    clsCheck n T cct wt = true := by
  rw [clsCheck, List.all_eq_true]
  intro e he
  obtain ⟨hl, hz⟩ := (mem_allT_iff _ _).mp he
  have hp : e.take k ∈ allT k := (mem_allT_iff _ _).mpr
    ⟨by simp [List.length_take, hl]; omega, fun c hc => hz c (List.mem_of_mem_take hc)⟩
  have := List.all_eq_true.mp h (e.take k) hp
  refine List.all_eq_true.mp this e (List.mem_map.mpr ⟨e.drop k, ?_, List.take_append_drop k e⟩)
  refine (mem_allT_iff _ _).mpr ⟨?_, fun c hc => hz c (List.mem_of_mem_drop hc)⟩
  simp [List.length_drop, List.length_take, hl]; omega

end Count
end FourColor

namespace FourColor
namespace Count

theorem all_of_flatten {α : Type*} (l : List α) (blocks : List (List α)) (f : α → Bool)
    (hcov : blocks.flatten = l) (h : ∀ b ∈ blocks, b.all f = true) : l.all f = true := by
  rw [← hcov, List.all_eq_true]
  intro x hx
  obtain ⟨b, hb, hxb⟩ := List.mem_flatten.mp hx
  exact List.all_eq_true.mp (h b hb) x hxb

end Count
end FourColor

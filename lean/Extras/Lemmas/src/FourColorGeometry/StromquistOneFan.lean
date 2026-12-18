import FourColorGeometry.StromquistOne
import FourColorGeometry.StromquistFan

/-!
# 1-irreducibility of the Pentagon chains (Stromquist Thm 5 applied)

* `oneIrred_rotSet`: 1-irreducibility does not depend on where the ring trace starts.
* `pent_oneIrred`: the Pentagon is 1-irreducible (`W_P` is 1-complete; finite check).
* `chain_oneIrred`, `fan4_oneIrred`: every configuration built from the Pentagon by
  2-extensions, in particular the n−4 fan for every `n ≥ 5`, is 1-irreducible: no
  reducer without interior vertices (Stromquist's simple AB-diagrams) exists.
-/

namespace FourColor
namespace Stromquist

open Color ValencyLowering

/-! ### Independence is invariant under rotation -/

theorem noAdj_cons_cons (x y : Bool) (r : List Bool) :
    noAdj (x :: y :: r) = (!(x && y) && noAdj (y :: r)) := rfl

theorem noAdj_snoc2 : ∀ (r : List Bool) (x z : Bool),
    noAdj (r ++ [x, z]) = (noAdj (r ++ [x]) && !(x && z))
  | [], x, z => by simp [noAdj]
  | [a], x, z => by simp [noAdj, Bool.and_comm]
  | a :: b :: r, x, z => by
    have ih := noAdj_snoc2 (b :: r) x z
    simp only [List.cons_append] at ih ⊢
    rw [noAdj_cons_cons, ih, noAdj_cons_cons, Bool.and_assoc]

theorem indep_rotate1 (Q : List Bool) (h : Indep Q) : Indep (Q.rotate 1) := by
  rcases Q with _ | ⟨x, _ | ⟨y, r⟩⟩
  · exact h
  · simpa using h
  · unfold Indep at h ⊢
    simp only [List.rotate_cons_succ, List.rotate_zero, List.take, List.cons_append,
      List.nil_append] at h ⊢
    have e : y :: (r ++ [x] ++ [y]) = (y :: r) ++ [x, y] := by simp
    rw [e, noAdj_snoc2]
    rw [noAdj_cons_cons] at h
    simp only [List.cons_append] at h ⊢
    revert h
    cases x <;> cases y <;> simp

theorem indep_rotate : ∀ (k : ℕ) (Q : List Bool), Indep Q → Indep (Q.rotate k)
  | 0, Q, h => by simpa using h
  | k + 1, Q, h => by
    rw [← List.rotate_rotate]
    exact indep_rotate1 _ (indep_rotate k Q h)

/-! ### Vertex colors of a rotated trace -/

theorem vcs_append1 : ∀ (x : Color) (r : List Color) (e : Color),
    vcs x (r ++ [e]) = vcs x r ++ [x + r.sum]
  | x, [], e => by simp [vcs]
  | x, f :: r, e => by
    simp only [List.cons_append, vcs, List.sum_cons, vcs_append1 (x + f) r e, add_assoc]

theorem vcs_shift : ∀ (x y : Color) (r : List Color),
    vcs (x + y) r = (vcs x r).map (· + y)
  | _, _, [] => rfl
  | x, y, f :: r => by
    simp only [vcs, List.map_cons]
    rw [show x + y + f = x + f + y by rw [add_assoc, add_comm y f, ← add_assoc],
      vcs_shift (x + f) y r]

theorem class_rotate1 (e : Color) (r : List Color) (Q : List Bool) (X : Color)
    (hs : (e :: r).sum = 0) (h : isClass (e :: r) Q X) :
    isClass ((e :: r).rotate 1) (Q.rotate 1) (X + e) := by
  unfold isClass at h ⊢
  rcases Q with _ | ⟨q, Q⟩
  · cases h
  simp only [vcs, zero_add, List.forall₂_cons] at h
  obtain ⟨hq, hr⟩ := h
  simp only [List.rotate_cons_succ, List.rotate_zero]
  have hrs : r.sum = e := by
    simp only [List.sum_cons] at hs
    exact eq_of_add_eq_zero' e r.sum hs
  have h1 : vcs 0 (r ++ [e]) = (vcs e r).map (· + e) ++ [0 + e] := by
    rw [vcs_append1, hrs, ← vcs_shift, add_self']
  rw [h1]
  refine List.rel_append ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
  · rw [List.forall₂_map_left_iff]
    refine hr.imp ?_
    intro c q' hcq
    rw [← hcq]
    exact ⟨fun h => add_right_cancel h, fun h => by rw [h]⟩
  · rw [← hq]
    exact ⟨fun h => (add_right_cancel h), fun h => by rw [h]⟩

/-! ### Rotation -/

theorem rotSet_zero (P : List Color → Prop) : rotSet 0 P = P := by
  funext t
  apply propext
  constructor
  · rintro ⟨s, hs, rfl⟩; simpa using hs
  · intro h; exact ⟨t, h, by simp⟩

theorem rotSet_succ (j : ℕ) (P : List Color → Prop) :
    rotSet (j + 1) P = rotSet 1 (rotSet j P) := by
  funext t
  apply propext
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s.rotate j, ⟨s, hs, rfl⟩, by rw [List.rotate_rotate]⟩
  · rintro ⟨s', ⟨s, hs, rfl⟩, rfl⟩
    exact ⟨s, hs, by rw [List.rotate_rotate]⟩

theorem oneIrred_rotSet1 (P : List Color → Prop) (n : ℕ) (h : OneIrred P n) :
    OneIrred (rotSet 1 P) n := by
  obtain ⟨U, hU, hUP, hUc⟩ := h
  refine ⟨rotSet 1 U, ?_, ?_, ?_⟩
  · rintro t ⟨s, hs, rfl⟩
    obtain ⟨hp, w, hm, hall⟩ := hU s hs
    refine ⟨fun g => ⟨s.map g, hp g, List.map_rotate _ _ _⟩, gramRot^[1] w, ?_, ?_⟩
    · rw [matchg_gramRot_iter]; exact hm
    · intro κ hκ
      have hb := rotate_back' κ 1
      set κ' := κ.rotate (κ.length - 1 % κ.length)
      have hm' : matchg [] κ' w = true := by
        rw [← matchg_gramRot_iter w 1 κ', hb]; exact hκ
      exact ⟨κ', hall κ' hm', hb.symm⟩
  · rintro t ⟨s, hs, rfl⟩
    obtain ⟨⟨hl, hnz, hsum⟩, hnP⟩ := hUP s hs
    refine ⟨⟨by simp [hl], fun c hc => hnz c (List.mem_rotate.mp hc), ?_⟩, ?_⟩
    · rw [(List.rotate_perm s 1).sum_eq]; exact hsum
    · rintro ⟨s', hs', he⟩
      rw [List.rotate_eq_rotate] at he
      exact hnP (he ▸ hs')
  · intro Q hQl hQi hQne
    have hn : 1 ≤ n := by
      rcases Q with _ | ⟨q, Q⟩
      · simp at hQne
      · simp at hQl; omega
    have hQ0 : (Q.rotate (n - 1)).rotate 1 = Q := by
      rw [List.rotate_rotate, Nat.sub_add_cancel hn, ← hQl, List.rotate_length]
    obtain ⟨s, X, hs, hcl⟩ := hUc (Q.rotate (n - 1)) (by simp [hQl])
      (indep_rotate _ _ hQi) (List.mem_rotate.mpr hQne)
    obtain ⟨⟨hl, -, hsum⟩, -⟩ := hUP s hs
    rcases s with _ | ⟨e, r⟩
    · simp at hl; omega
    have := class_rotate1 e r _ X hsum hcl
    rw [hQ0] at this
    exact ⟨(e :: r).rotate 1, X + e, ⟨e :: r, hs, rfl⟩, this⟩

theorem oneIrred_rotSet : ∀ (j : ℕ) (P : List Color → Prop) (n : ℕ),
    OneIrred P n → OneIrred (rotSet j P) n
  | 0, P, n, h => by rw [rotSet_zero]; exact h
  | j + 1, P, n, h => by
    rw [rotSet_succ]; exact oneIrred_rotSet1 _ _ (oneIrred_rotSet j P n h)

/-! ### Decidable color classes -/

def classB (X : Color) : List Color → List Bool → Bool
  | [], [] => true
  | c :: cs, q :: qs => (decide (c = X) == q) && classB X cs qs
  | _, _ => false

theorem classB_iff (X : Color) : ∀ (cs : List Color) (qs : List Bool),
    classB X cs qs = true ↔ List.Forall₂ (fun c q => (c = X ↔ q = true)) cs qs
  | [], [] => by simp [classB]
  | [], _ :: _ => by simp [classB]
  | _ :: _, [] => by simp [classB]
  | c :: cs, q :: qs => by
    rw [List.forall₂_cons, ← classB_iff X cs qs]
    simp only [classB, Bool.and_eq_true, beq_iff_eq]
    cases q <;> by_cases h : c = X <;> simp [h]

def allQ : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allQ k).flatMap (fun Q => [false :: Q, true :: Q])

theorem mem_allQ : ∀ (k : ℕ) (Q : List Bool), Q.length = k → Q ∈ allQ k
  | 0, [], _ => by simp [allQ]
  | 0, _ :: _, h => by simp at h
  | k + 1, [], h => by simp at h
  | k + 1, q :: Q, h => by
    simp only [allQ, List.mem_flatMap]
    exact ⟨Q, mem_allQ k Q (by simpa using h), by cases q <;> simp⟩

/-! ### The Pentagon is 1-irreducible -/

def pentOneCheck : Bool :=
  (allQ 5).all (fun Q => !noAdj (Q ++ Q.take 1) || !Q.contains true ||
    (words 5).any (fun α => wpB α && [c0, c1, c2, c3].any (fun X => classB X (vcs 0 α) Q)))

theorem pentOneCheck_true : pentOneCheck = true := by decide +kernel

theorem wpB_sum : ∀ e1 e2 e3 e4 e5 : Color, wpB [e1, e2, e3, e4, e5] = true →
    [e1, e2, e3, e4, e5].sum = 0 := by decide +kernel

/-- **The Pentagon is 1-irreducible** (Stromquist: `W_P` is 1-complete). -/
theorem pent_oneIrred : OneIrred pent 5 := by
  refine ⟨fun κ => wpB κ = true, wp_closed, ?_, ?_⟩
  · intro α hα
    obtain ⟨e1, e2, e3, e4, e5, rfl⟩ := wpB_shape α hα
    exact ⟨⟨rfl, wpB_nz _ _ _ _ _ hα, wpB_sum _ _ _ _ _ hα⟩,
      fun hp => pent_wp_disjoint e1 e2 e3 e4 e5 ⟨hp, hα⟩⟩
  · intro Q hQl hQi hQne
    have h := List.all_eq_true.mp pentOneCheck_true Q (mem_allQ 5 Q hQl)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at h
    rcases h with (h | h) | h
    · unfold Indep at hQi; rw [hQi] at h; simp at h
    · simp [hQne] at h
    · obtain ⟨α, -, hα⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, List.any_eq_true] at hα
      obtain ⟨hw, X, -, hX⟩ := hα
      exact ⟨α, X, hw, (classB_iff X _ _).mp hX⟩

/-! ### Chains of 2-extensions, and the n−4 fan -/

/-- **Every configuration built from the Pentagon by 2-extensions is 1-irreducible**
(Stromquist 1975, Thm 5 applied along the chain). -/
theorem chain_oneIrred : ∀ js : List ℕ, OneIrred (chain js) (js.length + 5)
  | [] => pent_oneIrred
  | j :: js => by
    have h := oneIrred_rotSet j _ _ (chain_oneIrred js)
    rw [show js.length + 5 = js.length + 2 + 3 by omega] at h
    have h2 := one_irred_ext2 _ _ h
    show OneIrred (ext2 (rotSet j (chain js))) (js.length + 1 + 5)
    rw [show js.length + 1 + 5 = js.length + 2 + 4 by omega]
    exact h2

/-- **The n−4 fan is 1-irreducible for every hub valence `n ≥ 5`**: it has no reducer
without interior vertices (Stromquist's simple AB-diagrams). -/
theorem fan4_oneIrred (n : ℕ) (hn : 5 ≤ n) : OneIrred (fan4 n) (n + 1) := by
  have := chain_oneIrred (fan4Seq n)
  rwa [fan4Seq_length n hn] at this

/-! ### Negative control: the Square (a vertex of degree 4) is not 1-irreducible -/

/-- Ring traces of the Square that extend: proper, at most three colors. -/
def sqB : List Color → Bool
  | [e1, e2, e3, e4] =>
    [(0 : Color), .c1, .c2, .c3].any (fun c => decide (c ∉ [0, e1, e1 + e2, e1 + e2 + e3]))
  | _ => false

theorem sq_check : ∀ e1 e2 e3 e4 X : Color, sqB [e1, e2, e3, e4] = false →
    classB X (vcs 0 [e1, e2, e3, e4]) [true, false, true, false] = false := by decide +kernel

/-- Control: the 4-ring set `{v0, v2}` is a color class of no 4-colored ring, so no set
of non-extending colorings is 1-complete. -/
theorem sq_not_oneIrred : ¬ OneIrred (fun κ => sqB κ = true) 4 := by
  rintro ⟨U, -, hUP, hUc⟩
  obtain ⟨α, X, hα, hcl⟩ := hUc [true, false, true, false] rfl rfl (by simp)
  obtain ⟨⟨hl, -, -⟩, hn⟩ := hUP α hα
  rcases α with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | ⟨e4, _ | ⟨e5, α⟩⟩⟩⟩⟩ <;> simp at hl
  have h := sq_check e1 e2 e3 e4 X (by simpa using hn)
  rw [(classB_iff X _ _).mpr hcl] at h
  exact absurd h (by decide)

end Stromquist
end FourColor

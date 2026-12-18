import Heesch.Dis.Rule
import Heesch.Dis.Words

/-!
# The no-6s rule as word-indexed moves (stage 3, part 2)

Scale 210: a dart of a 5-face carries 42, a dart of a 7-face carries -30 (`dartCharge`).
Stages (each a finite family of moves along words, so each keeps the total, `sum_stage`):
* A: a corner of a 777 triangle sends `-30/p'` across each edge whose far triangle is `pos`
  (has a 5-corner in a cluster of at least three 5s); `p'` = number of such edges.
* B: a 7-corner of a triangle with 5-corners sends everything to them, equally.
* C1: a 5-dart sends a fifth to each other dart of its face.
* C2: a 5-dart sends `1/|R|` along each route of `R` (one route per face of its cluster, position BFS).
* C3: C1 again.
-/

namespace FourColor.WinnMayer.Heesch.Dis

open FourColor FourColor.Hypermap

/-! ## Words and view programs -/

def nW (k : ℕ) : List L3 := (List.replicate k [L3.fi, L3.e]).flatten
def nbW (i : ℕ) : List L3 := List.replicate i .f ++ [.e]
def wA (k : ℕ) : List L3 := nW k ++ [.e]

def anyQ {α : Type} : List α → (α → Q Bool) → Q Bool
  | [], _ => pure false
  | a :: l, p => do if ← p a then pure true else anyQ l p

def allQ {α : Type} : List α → (α → Q Bool) → Q Bool
  | [], _ => pure true
  | a :: l, p => do if ← p a then allQ l p else pure false

def isQ (w : List L3) (a : ℕ) : Q Bool := do let b ← askQ w; pure (b == a)

/-- A 5-face with two 5-neighbours, or a 5-neighbour with a further 5-neighbour. -/
def bigFiveQ : Q Bool := do
  if ← isQ [] 5 then
    anyQ (List.range 5) fun i => do
      if ← isQ (nbW i) 5 then
        if ← anyQ ((List.range 5).filter (i < ·)) (fun j => isQ (nbW j) 5) then pure true
        else anyQ [1, 2, 3, 4] (fun j => isQ (nbW i ++ nbW j) 5)
      else pure false
  else pure false

def posQ : Q Bool := anyQ [0, 1, 2] fun k => bigFiveQ.shift (nW k)

def tri777Q : Q Bool := allQ [0, 1, 2] fun k => isQ (nW k) 7

/-- Position BFS over 5-faces: one route per face of the cluster, `[]` if five or more faces. -/
def bfsQ : ℕ → List (List L3) → List (List L3 × List ℕ) → Q (List (List L3))
  | 0, _, _ => pure []
  | fuel + 1, R, frontier => do
    let step : List (List L3) × List (List L3 × List ℕ) → (List L3 × List ℕ) →
        Q (List (List L3) × List (List L3 × List ℕ)) := fun acc rp => do
      let mut acc := acc
      for i in rp.2 do
        if acc.1.length < 5 then
          let w := rp.1 ++ nbW i
          if ← isQ w 5 then acc := (acc.1 ++ [w], acc.2 ++ [(w, [2, 3])])
      pure acc
    let (R', nf) ← frontier.foldlM step (R, [])
    if 5 ≤ R'.length then pure []
    else if nf = [] then pure R' else bfsQ fuel R' nf

def routesQ : Q (List (List L3)) := do
  if ← isQ [] 5 then bfsQ 5 [[]] [([], List.range 5)] else pure []

def fam : List (List L3) :=
  [] :: (List.range 5).flatMap fun i => nbW i :: ([2, 3].flatMap fun j =>
    (nbW i ++ nbW j) :: ([2, 3].map fun k => nbW i ++ nbW j ++ nbW k))

def allFiveQ (r : List L3) : Q Bool := allQ (List.range (r.length + 1)) fun j => isQ (r.take j) 5


/-! ## Permutations of words -/

section Defs
variable {D : Type} [Finite D] (G : Hypermap D)

def perm3P : L3 → Equiv.Perm D
  | .e => G.edge | .f => G.face | .fi => G.face⁻¹

def permWP : List L3 → Equiv.Perm D
  | [] => 1
  | l :: w => permWP w * perm3P G l

theorem permWP_apply (w : List L3) (x : D) : permWP G w x = permW G w x := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    simp only [permWP, Equiv.Perm.mul_apply, ih, permW]
    congr 1
    cases l <;> rfl

/-- **Conservation** for one stage of moves. -/
theorem sum_stage [Fintype D] {ι : Type} (s : Finset ι) (c : D → ℚ) (σ : ι → Equiv.Perm D)
    (τ : ι → D → ℚ) :
    (∑ x, (c x - ∑ i ∈ s, τ i x + ∑ i ∈ s, τ i ((σ i).symm x))) = ∑ x, c x := by
  have h : ∀ i, (∑ x, τ i ((σ i).symm x)) = ∑ x, τ i x := fun i => Equiv.sum_comp (σ i).symm (τ i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := s), Finset.sum_comm (s := Finset.univ) (t := s)]
  simp [h]

/-- One stage: charge `c`, moves `τ i` along words `w i` for `i ∈ s`. -/
noncomputable def stage {ι : Type} (s : Finset ι) (w : ι → List L3) (τ : ι → D → ℚ) (c : D → ℚ)
    (x : D) : ℚ :=
  c x - ∑ i ∈ s, τ i x + ∑ i ∈ s, τ i ((permWP G (w i)).symm x)

theorem sum_stage' [Fintype D] {ι : Type} (s : Finset ι) (w : ι → List L3) (τ : ι → D → ℚ)
    (c : D → ℚ) : (∑ x, stage G s w τ c x) = ∑ x, c x :=
  sum_stage s c (fun i => permWP G (w i)) τ

/-! ## The rule -/

noncomputable def c0 (x : D) : ℚ := (dartCharge G x : ℚ)
noncomputable def posD (x : D) : Bool := posQ.at G x
noncomputable def tri777D (x : D) : Bool := tri777Q.at G x
noncomputable def pcnt (y : D) : ℕ :=
  ((List.range 3).filter fun k => posD G (permW G (wA k) y)).length

noncomputable def τA (k : ℕ) (y : D) : ℚ :=
  if tri777D G y ∧ posD G (permW G (wA k) y) then -30 / (pcnt G y : ℚ) else 0

noncomputable def c1 : D → ℚ := stage G (Finset.range 3) wA (τA G) (c0 G)

noncomputable def mcnt (y : D) : ℕ :=
  ((List.range 2).filter fun k => G.arity (permW G (nW (k + 1)) y) = 5).length

noncomputable def τB (k : ℕ) (y : D) : ℚ :=
  if G.arity y = 7 ∧ G.arity (permW G (nW (k + 1)) y) = 5 then c1 G y / (mcnt G y : ℚ) else 0

noncomputable def c2 : D → ℚ := stage G (Finset.range 2) (fun k => nW (k + 1)) (τB G) (c1 G)

noncomputable def τF (c : D → ℚ) (k : ℕ) (y : D) : ℚ := if G.arity y = 5 then c y / 5 else 0

noncomputable def c3 : D → ℚ :=
  stage G (Finset.range 4) (fun k => List.replicate (k + 1) .f) (τF G (c2 G)) (c2 G)

noncomputable def routesD (y : D) : List (List L3) := routesQ.at G y
noncomputable def allFiveD (r : List L3) (y : D) : Bool := (allFiveQ r).at G y

noncomputable def τC (r : List L3) (y : D) : ℚ :=
  if G.arity y = 5 ∧ allFiveD G r y ∧ r ∈ routesD G y then c3 G y / ((routesD G y).length : ℚ) else 0

noncomputable def c4 : D → ℚ := stage G fam.toFinset id (τC G) (c3 G)

noncomputable def c5 : D → ℚ :=
  stage G (Finset.range 4) (fun k => List.replicate (k + 1) .f) (τF G (c4 G)) (c4 G)

theorem sum_c5 [Fintype D] : (∑ x, c5 G x) = ∑ x, c0 G x := by
  simp only [c5, c4, c3, c2, c1, sum_stage']

end Defs


/-! ## Evaluating view programs on `G` -/

section At
variable {D : Type} [Finite D] (G : Hypermap D)

theorem Q.at_pure {α : Type} [Inhabited α] (a : α) (x : D) : (Q.pure a).at G x = a := rfl

theorem Q.at_bind {α β : Type} [Inhabited α] [Inhabited β] (q : Q α) (f : α → Q β) (x : D) :
    (q.bind f).at G x = (f (q.at G x)).at G x := by
  have h := Q.run_OG G (q.bind f) x
  rw [Q.run_bind, Q.run_OG] at h
  simp only [Option.bind_some] at h
  rw [Q.run_OG] at h
  exact (Option.some.inj h).symm

theorem Q.at_ask (w : List L3) (k : ℕ → Q Bool) (x : D) :
    (Q.ask w k).at G x = (k (G.arity (permW G w x))).at G x := by
  simp [Q.at, Q.run, OG]

theorem isQ_at (w : List L3) (a : ℕ) (x : D) :
    (isQ w a).at G x = (G.arity (permW G w x) == a) := by
  simp [isQ, askQ, bind, Q.bind, Q.at, Q.run, OG, pure]

theorem anyQ_at {α : Type} (l : List α) (p : α → Q Bool) (x : D) :
    (anyQ l p).at G x = true ↔ ∃ a ∈ l, (p a).at G x = true := by
  induction l with
  | nil => simp [anyQ, pure, Q.at, Q.run]
  | cons a l ih =>
    simp only [anyQ, bind]
    rw [Q.at_bind]
    cases h : (p a).at G x
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, exists_eq_or_imp, h, false_or]
    · simp only [↓reduceIte, List.mem_cons, exists_eq_or_imp, h, true_or, iff_true]
      rfl

theorem allQ_at {α : Type} (l : List α) (p : α → Q Bool) (x : D) :
    (allQ l p).at G x = true ↔ ∀ a ∈ l, (p a).at G x = true := by
  induction l with
  | nil => simp [allQ, pure, Q.at, Q.run]
  | cons a l ih =>
    simp only [allQ, bind]
    rw [Q.at_bind]
    cases h : (p a).at G x
    · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, forall_eq_or_imp, h, false_and,
        iff_false]
      exact Bool.false_ne_true
    · simp only [↓reduceIte, ih, List.mem_cons, forall_eq_or_imp, h, true_and]

end At


/-! ## Darts of 7-faces end non-positive -/

section Seven
variable {D : Type} [Finite D] {G : Hypermap D}

theorem permW_symm (w : List L3) (x : D) : permW G w ((permWP G w).symm x) = x := by
  rw [← permWP_apply, Equiv.apply_symm_apply]

theorem arity_permW_f (j : ℕ) (y : D) : G.arity (permW G (List.replicate j .f) y) = G.arity y := by
  rw [permW_face, G.arity_iterate_face]

theorem arity_symm_f (j : ℕ) (x : D) :
    G.arity ((permWP G (List.replicate j .f)).symm x) = G.arity x := by
  conv_rhs => rw [← permW_symm (G := G) (List.replicate j .f) x]
  rw [arity_permW_f]

theorem stage_eq_of_zero {ι : Type} (s : Finset ι) (w : ι → List L3) (τ : ι → D → ℚ) (c : D → ℚ)
    (x : D) (h1 : ∀ i ∈ s, τ i x = 0) (h2 : ∀ i ∈ s, τ i ((permWP G (w i)).symm x) = 0) :
    stage G s w τ c x = c x := by
  simp only [stage, Finset.sum_eq_zero h1, Finset.sum_eq_zero h2]; ring

theorem τF_seven {c : D → ℚ} {k : ℕ} {x : D} (hx : G.arity x = 7) :
    τF G c k x = 0 ∧ τF G c k ((permWP G (List.replicate (k + 1) .f)).symm x) = 0 := by
  simp [τF, hx, arity_symm_f]

theorem allFiveD_last {r : List L3} {z : D} (h : allFiveD G r z = true) :
    G.arity (permW G r z) = 5 := by
  have := (allQ_at G _ _ z).mp h r.length (List.mem_range.mpr (Nat.lt_succ_self _))
  rw [isQ_at, List.take_length] at this
  simpa using this

theorem τC_seven {r : List L3} {x : D} (hx : G.arity x = 7) :
    τC G r x = 0 ∧ τC G r ((permWP G r).symm x) = 0 := by
  refine ⟨by simp [τC, hx], ?_⟩
  unfold τC
  rw [if_neg]
  rintro ⟨-, h2, -⟩
  have := allFiveD_last h2
  rw [permW_symm, hx] at this
  exact absurd this (by norm_num)

theorem c5_eq_c2_of_seven {x : D} (hx : G.arity x = 7) : c5 G x = c2 G x := by
  rw [c5, stage_eq_of_zero _ _ _ _ _ (fun k _ => (τF_seven hx).1) (fun k _ => (τF_seven hx).2),
    c4, stage_eq_of_zero fam.toFinset id (τC G) (c3 G) x (fun r _ => (τC_seven hx).1)
      (fun r _ => (τC_seven hx).2),
    c3, stage_eq_of_zero _ _ _ _ _ (fun k _ => (τF_seven hx).1) (fun k _ => (τF_seven hx).2)]

theorem bigFive_not_five {y : D} (hy : G.arity y ≠ 5) : bigFiveQ.at G y = false := by
  unfold bigFiveQ
  simp only [bind]
  rw [Q.at_bind, isQ_at]
  have : (G.arity (permW G [] y) == 5) = false := by simpa [permW] using hy
  rw [this]
  rfl

theorem posD_false {x : D} (h : ∀ k ∈ [0, 1, 2], G.arity (permW G (nW k) x) ≠ 5) : posD G x = false := by
  unfold posD posQ
  cases hq : (anyQ [0, 1, 2] fun k => bigFiveQ.shift (nW k)).at G x
  · rfl
  · obtain ⟨k, hk, hk'⟩ := (anyQ_at G _ _ x).mp hq
    rw [Q.at_shift, bigFive_not_five (h k hk)] at hk'
    exact absurd hk' (by simp)

theorem c2_seven_le (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7) {x : D} (hx : G.arity x = 7) :
    c2 G x ≤ 0 := by
  have hin : ∀ k ∈ Finset.range 2, τB G k ((permWP G (nW (k + 1))).symm x) = 0 := by
    intro k _; unfold τB; rw [if_neg]; rintro ⟨-, h⟩; rw [permW_symm, hx] at h; norm_num at h
  unfold c2 stage
  rw [Finset.sum_eq_zero hin, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have a0 : G.arity (permW G (nW 0) x) = 7 := hx
  rcases h57 (permW G (nW 1) x) with h1 | h1 <;> rcases h57 (permW G (nW 2) x) with h2 | h2
  · simp [τB, mcnt, hx, h1, h2, List.range_succ]
  · simp [τB, mcnt, hx, h1, h2, List.range_succ]
  · simp [τB, mcnt, hx, h1, h2, List.range_succ]
  · -- a 777 triangle: c1 x ≤ 0
    have hτB : τB G 0 x = 0 ∧ τB G 1 x = 0 := by simp [τB, h1, h2]
    rw [hτB.1, hτB.2]
    have hpos : posD G x = false := posD_false (by
      intro k hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> simp_all)
    have hinA : ∀ k ∈ Finset.range 3, τA G k ((permWP G (wA k)).symm x) = 0 := by
      intro k _; unfold τA; rw [if_neg]; rintro ⟨-, h⟩; rw [permW_symm, hpos] at h; exact absurd h (by simp)
    have htri : tri777D G x = true := by
      unfold tri777D tri777Q
      rw [allQ_at]
      intro k hk; rw [isQ_at]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> simp_all
    unfold c1 stage
    rw [Finset.sum_eq_zero hinA, add_zero]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c0, dartCharge, hx]
    unfold τA pcnt
    simp only [htri, true_and]
    have hr : List.range 3 = [0, 1, 2] := rfl
    rw [hr]
    simp only [List.filter_cons, List.filter_nil]
    generalize posD G (permW G (wA 0) x) = p0
    generalize posD G (permW G (wA 1) x) = p1
    generalize posD G (permW G (wA 2) x) = p2
    cases p0 <;> cases p1 <;> cases p2 <;> norm_num

theorem c5_seven_le (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7) {x : D} (hx : G.arity x = 7) :
    c5 G x ≤ 0 := by
  rw [c5_eq_c2_of_seven hx]; exact c2_seven_le h57 hx

end Seven


/-- **Reduction to 5-darts.** In an all-5/7 minimal counter-example some 5-dart ends positive. -/
theorem exists_five_pos {D : Type} [Finite D] {G : Hypermap D} (hmin : G.MinimalCounterExample)
    (h57 : ∀ y, G.arity y = 5 ∨ G.arity y = 7) : ∃ x, G.arity x = 5 ∧ 0 < c5 G x := by
  classical
  have : Fintype D := Fintype.ofFinite D
  by_contra hno
  push Not at hno
  have hle : ∀ x, c5 G x ≤ 0 := fun x => by
    rcases h57 x with h | h
    · exact hno x h
    · exact c5_seven_le h57 h
  have hsum := sum_c5 G
  have h0 : (∑ x, c0 G x) = 2520 := by
    simp only [c0]
    rw [← Int.cast_sum, sum_dartCharge G hmin h57]; norm_num
  have : (∑ x, c5 G x) ≤ 0 := Finset.sum_nonpos fun x _ => hle x
  rw [hsum, h0] at this; norm_num at this

end FourColor.WinnMayer.Heesch.Dis

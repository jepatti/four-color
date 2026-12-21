import FCT.Map
import FCT.Perm.Euler

/-!
# Euler defect of a map, and how one transposition step moves it

For a map `M`, `defect M = |D| + 2·components − (edges + nodes + faces)` (orbit counts).
`euler_le` says the defect is a natural number (genus ≥ 0), and `M.Planar ↔ defect = 0`.

A *step* multiplies two of the three permutations by one transposition `(a b)`, on the
inner sides, so that the product relation `n ∘ f ∘ e = id` survives:
`stepEN : (e (a b), (a b) n, f)`, `stepNF : (e, n (a b), (a b) f)`, `stepFE : ((a b) e, n, f (a b))`.
Every edit of a map we use (deleting or contracting an edge, isolating a dart) is a few steps.

* `defect_split_split`: if `a ≠ b` lie on one cycle of each of the two changed permutations,
  the defect does not grow (so planarity is kept).
* `defect_split_merge`: if they lie on one cycle of the first and on different cycles of the
  second, and are still connected afterwards, the defect is unchanged.

Ours; nothing here comes from the Lean port.
-/

namespace FCT

open Equiv Function Relation

universe u

variable {α : Type u}

theorem linkRel_rot (p q r : Perm α) : linkRel p q r = linkRel q r p := by
  funext x y; apply propext; unfold linkRel; tauto

theorem linkSetoid_rot (p q r : Perm α) : linkSetoid p q r = linkSetoid q r p := by
  ext x y
  show EqvGen (linkRel p q r) x y ↔ EqvGen (linkRel q r p) x y
  rw [linkRel_rot]

theorem ncomp_rot (p q r : Perm α) : ncomp p q r = ncomp q r p := by
  unfold ncomp; rw [linkSetoid_rot]

namespace Map

variable {D : Type u} (M : Map D)

theorem prod_one : M.n * M.f * M.e = 1 := Perm.ext fun x => M.nfe x

theorem components_eq : M.components = ncomp M.e M.n M.f := rfl

theorem orbits_eq (p : Perm D) : orbits p = ncyc p := rfl

/-- **Genus ≥ 0** (Euler inequality). -/
theorem euler_le [Finite D] :
    orbits M.e + orbits M.n + orbits M.f ≤ Nat.card D + 2 * M.components :=
  euler_ineq M.e M.n M.f M.prod_one

/-- The Euler defect (twice the genus). -/
noncomputable def defect : ℕ :=
  Nat.card D + 2 * M.components - (orbits M.e + orbits M.n + orbits M.f)

theorem planar_iff_defect [Finite D] : M.Planar ↔ M.defect = 0 := by
  have := M.euler_le
  unfold Planar defect; omega

/-- Darts connected in a map. -/
def Conn (x y : D) : Prop := EqvGen M.Link x y

section Accounting

variable [Finite D]

/-- Defect comparison from orbit and component counts (a helper for `omega`). -/
theorem defect_le_of_counts (M' : Map D)
    (hsum : orbits M'.e + orbits M'.n + orbits M'.f + 2 * M.components ≥
      orbits M.e + orbits M.n + orbits M.f + 2 * M'.components) :
    M'.defect ≤ M.defect := by
  have h1 := M.euler_le; have h2 := M'.euler_le
  unfold defect; omega

theorem defect_eq_of_counts (M' : Map D)
    (hsum : orbits M'.e + orbits M'.n + orbits M'.f + 2 * M.components =
      orbits M.e + orbits M.n + orbits M.f + 2 * M'.components) :
    M'.defect = M.defect := by
  have h1 := M.euler_le; have h2 := M'.euler_le
  unfold defect; omega

theorem conn_of_sameCycle_e {x y : D} (h : M.e.SameCycle x y) : M.Conn x y :=
  sameCycle_rec M.e (EqvGen.is_equivalence _) (fun _ => EqvGen.rel _ _ (Or.inl rfl)) h

theorem conn_of_sameCycle_n {x y : D} (h : M.n.SameCycle x y) : M.Conn x y :=
  sameCycle_rec M.n (EqvGen.is_equivalence _) (fun _ => EqvGen.rel _ _ (Or.inr (Or.inl rfl))) h

theorem conn_of_sameCycle_f {x y : D} (h : M.f.SameCycle x y) : M.Conn x y :=
  sameCycle_rec M.f (EqvGen.is_equivalence _) (fun _ => EqvGen.rel _ _ (Or.inr (Or.inr rfl))) h

end Accounting

variable [DecidableEq D] (a b : D)

/-- Step on `e` and `n`. -/
def stepEN : Map D :=
  ⟨M.e * swap a b, swap a b * M.n, M.f, fun x => by simp [Perm.mul_apply, M.nfe]⟩

/-- Step on `n` and `f`. -/
def stepNF : Map D :=
  ⟨M.e, M.n * swap a b, swap a b * M.f, fun x => by simp [Perm.mul_apply, M.nfe]⟩

/-- Step on `f` and `e`. -/
def stepFE : Map D :=
  ⟨swap a b * M.e, M.n, M.f * swap a b, fun x => by simp [Perm.mul_apply, M.nfe]⟩

/-- Generic accounting for a step on the pair `(p, q)` of the triple `(p, q, r)`. -/
theorem step_counts [Finite D] (p q r : Perm D) (hab : EqvGen (linkRel p q r) a b) :
    ncomp p q r ≤ ncomp (p * swap a b) (swap a b * q) r ∧
    ncomp (p * swap a b) (swap a b * q) r ≤ ncomp p q r + 1 ∧
    (EqvGen (linkRel (p * swap a b) (swap a b * q) r) a b →
      ncomp (p * swap a b) (swap a b * q) r = ncomp p q r) :=
  ncomp_step p q r a b hab

section Steps

variable [Finite D]

/-- Split `e` and `n`: the defect does not grow. -/
theorem defect_stepEN_le (hab : a ≠ b) (he : M.e.SameCycle a b) (hn : M.n.SameCycle a b) :
    (M.stepEN a b).defect ≤ M.defect := by
  have c := step_counts a b M.e M.n M.f (M.conn_of_sameCycle_e he)
  have h1 := ncyc_swapR_split M.e a b hab he
  have h2 := ncyc_swapL_split M.n a b hab hn
  unfold swapR at h1
  apply defect_le_of_counts M _
  show ncyc (M.e * swap a b) + ncyc (swap a b * M.n) + ncyc M.f + 2 * ncomp M.e M.n M.f ≥
    ncyc M.e + ncyc M.n + ncyc M.f + 2 * ncomp (M.e * swap a b) (swap a b * M.n) M.f
  omega

/-- Split `n` and `f`: the defect does not grow. -/
theorem defect_stepNF_le (hab : a ≠ b) (hn : M.n.SameCycle a b) (hf : M.f.SameCycle a b) :
    (M.stepNF a b).defect ≤ M.defect := by
  have c := step_counts a b M.n M.f M.e
    (by rw [← linkRel_rot]; exact M.conn_of_sameCycle_n hn)
  have h1 := ncyc_swapR_split M.n a b hab hn
  have h2 := ncyc_swapL_split M.f a b hab hf
  unfold swapR at h1
  rw [← ncomp_rot M.e M.n M.f, ← ncomp_rot M.e (M.n * swap a b)] at c
  apply defect_le_of_counts M _
  show ncyc M.e + ncyc (M.n * swap a b) + ncyc (swap a b * M.f) + 2 * ncomp M.e M.n M.f ≥
    ncyc M.e + ncyc M.n + ncyc M.f + 2 * ncomp M.e (M.n * swap a b) (swap a b * M.f)
  omega

/-- Split `f` and `e`: the defect does not grow. -/
theorem defect_stepFE_le (hab : a ≠ b) (hf : M.f.SameCycle a b) (he : M.e.SameCycle a b) :
    (M.stepFE a b).defect ≤ M.defect := by
  have c := step_counts a b M.f M.e M.n
    (by rw [linkRel_rot]; exact M.conn_of_sameCycle_f hf)
  have h1 := ncyc_swapR_split M.f a b hab hf
  have h2 := ncyc_swapL_split M.e a b hab he
  unfold swapR at h1
  rw [ncomp_rot M.f M.e M.n, ncomp_rot (M.f * swap a b)] at c
  apply defect_le_of_counts M _
  show ncyc (swap a b * M.e) + ncyc M.n + ncyc (M.f * swap a b) + 2 * ncomp M.e M.n M.f ≥
    ncyc M.e + ncyc M.n + ncyc M.f + 2 * ncomp (swap a b * M.e) M.n (M.f * swap a b)
  omega

/-- Merge `f`, split `e`, still connected afterwards: same defect. -/
theorem defect_stepFE_eq_of_merge_split (hf : ¬ M.f.SameCycle a b) (he : M.e.SameCycle a b)
    (hab : a ≠ b) (hc : (M.stepFE a b).Conn a b) :
    (M.stepFE a b).defect = M.defect := by
  have c := step_counts a b M.f M.e M.n
    (by rw [linkRel_rot]; exact M.conn_of_sameCycle_e he)
  have h1 := ncyc_swapR_merge M.f a b hf
  have h2 := ncyc_swapL_split M.e a b hab he
  unfold swapR at h1
  have hc' : EqvGen (linkRel (M.f * swap a b) (swap a b * M.e) M.n) a b := by
    have : linkRel (M.f * swap a b) (swap a b * M.e) M.n = (M.stepFE a b).Link := by
      rw [linkRel_rot]; rfl
    rw [this]; exact hc
  have c3 := c.2.2 hc'
  rw [ncomp_rot M.f M.e M.n, ncomp_rot (M.f * swap a b)] at c3
  apply defect_eq_of_counts
  show ncyc (swap a b * M.e) + ncyc M.n + ncyc (M.f * swap a b) + 2 * ncomp M.e M.n M.f =
    ncyc M.e + ncyc M.n + ncyc M.f + 2 * ncomp (swap a b * M.e) M.n (M.f * swap a b)
  omega

/-- Split `e`, merge `n`, still connected afterwards: same defect. -/
theorem defect_stepEN_eq_of_split_merge (he : M.e.SameCycle a b) (hn : ¬ M.n.SameCycle a b)
    (hab : a ≠ b) (hc : (M.stepEN a b).Conn a b) :
    (M.stepEN a b).defect = M.defect := by
  have c := step_counts a b M.e M.n M.f (M.conn_of_sameCycle_e he)
  have h1 := ncyc_swapR_split M.e a b hab he
  have h2 := ncyc_swapL_merge M.n a b hn
  unfold swapR at h1
  have c3 := c.2.2 hc
  apply defect_eq_of_counts
  show ncyc (M.e * swap a b) + ncyc (swap a b * M.n) + ncyc M.f + 2 * ncomp M.e M.n M.f =
    ncyc M.e + ncyc M.n + ncyc M.f + 2 * ncomp (M.e * swap a b) (swap a b * M.n) M.f
  omega

end Steps

end Map

end FCT

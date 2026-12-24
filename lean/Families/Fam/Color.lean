module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# Colors, renamings and color sums round a ring

The four colors form a group in which every color is its own inverse. The color of an edge is the sum of the colors on its two
sides. A renaming is one of the six permutations of `c1, c2, c3`; it respects sums.
-/

namespace Fam

inductive Color
  | c0 | c1 | c2 | c3
  deriving DecidableEq, Repr, Inhabited

namespace Color

instance : Fintype Color := ⟨⟨[c0, c1, c2, c3], by decide⟩, fun c => by cases c <;> decide⟩

protected def add : Color → Color → Color
  | c0, d => d
  | c1, c0 => c1 | c1, c1 => c0 | c1, c2 => c3 | c1, c3 => c2
  | c2, c0 => c2 | c2, c1 => c3 | c2, c2 => c0 | c2, c3 => c1
  | c3, c0 => c3 | c3, c1 => c2 | c3, c2 => c1 | c3, c3 => c0

instance : AddCommGroup Color where
  add := Color.add
  zero := c0
  neg := id
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  add_comm := by decide
  nsmul := @nsmulRec Color ⟨c0⟩ ⟨Color.add⟩
  zsmul := @zsmulRec Color ⟨c0⟩ ⟨Color.add⟩ ⟨id⟩ (@nsmulRec Color ⟨c0⟩ ⟨Color.add⟩)

@[simp] theorem c0_eq_zero : c0 = 0 := rfl

@[simp] theorem add_self (c : Color) : c + c = 0 := by cases c <;> rfl

theorem add_eq_zero_iff : ∀ {c d : Color}, c + d = 0 ↔ c = d := by decide

/-- the color with number `n` -/
def of : ℕ → Color
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | _ => c3

/-- the number of a color -/
def num : Color → ℕ
  | c0 => 0
  | c1 => 1
  | c2 => 2
  | c3 => 3

@[simp] theorem of_num (c : Color) : of c.num = c := by cases c <;> rfl

theorem num_lt (c : Color) : c.num < 4 := by cases c <;> decide

theorem num_of {a : ℕ} (h : a < 4) : (of a).num = a := by
  interval_cases a <;> rfl

theorem of_inj {a b : ℕ} (ha : a < 4) (hb : b < 4) (h : of a = of b) : a = b := by
  rw [← num_of ha, ← num_of hb, h]

theorem of_xor {a b : ℕ} (ha : a < 4) (hb : b < 4) : of (a ^^^ b) = of a + of b := by
  interval_cases a <;> interval_cases b <;> rfl

end Color

open Color

/-- a renaming of the three colors `c1, c2, c3` -/
inductive Ren
  | same | swap23 | swap12 | rot | tor | swap13
  deriving DecidableEq, Repr, Inhabited

namespace Ren

instance : Fintype Ren := ⟨⟨[same, swap23, swap12, rot, tor, swap13], by decide⟩, fun c => by cases c <;> decide⟩

def app : Ren → Color → Color
  | same, c => c
  | swap23, c0 => c0 | swap23, c1 => c1 | swap23, c2 => c3 | swap23, c3 => c2
  | swap12, c0 => c0 | swap12, c1 => c2 | swap12, c2 => c1 | swap12, c3 => c3
  | rot, c0 => c0 | rot, c1 => c2 | rot, c2 => c3 | rot, c3 => c1
  | tor, c0 => c0 | tor, c1 => c3 | tor, c2 => c1 | tor, c3 => c2
  | swap13, c0 => c0 | swap13, c1 => c3 | swap13, c2 => c2 | swap13, c3 => c1

instance : CoeFun Ren fun _ => Color → Color := ⟨app⟩

/-- the renaming with the given images of `c1` and `c2` -/
def ofImages : Color → Color → Ren
  | c1, c3 => swap23
  | c2, c1 => swap12
  | c2, c3 => rot
  | c3, c1 => tor
  | c3, c2 => swap13
  | _, _ => same

instance : Group Ren where
  mul g h := ofImages (g (h c1)) (g (h c2))
  one := same
  inv g := match g with | rot => tor | tor => rot | g => g
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide

@[simp] theorem same_eq_one : same = 1 := rfl
@[simp] theorem one_apply (c : Color) : (1 : Ren) c = c := by cases c <;> rfl
@[simp] theorem app_one : app 1 = id := by funext c; exact one_apply c
@[simp] theorem mul_apply : ∀ (g h : Ren) (c : Color), (g * h) c = g (h c) := by decide
@[simp] theorem apply_zero (g : Ren) : g 0 = 0 := by cases g <;> rfl
theorem apply_c0 (g : Ren) : g c0 = c0 := by cases g <;> rfl
@[simp] theorem apply_add : ∀ (g : Ren) (c d : Color), g (c + d) = g c + g d := by decide
@[simp] theorem apply_eq_zero : ∀ {g : Ren} {c : Color}, g c = 0 ↔ c = 0 := by decide
theorem apply_injective (g : Ren) : Function.Injective g := by
  have h : ∀ (g : Ren) (c d : Color), g c = g d → c = d := by decide
  exact fun {c d} => h g c d
@[simp] theorem inv_apply_apply : ∀ (g : Ren) (c : Color), g⁻¹ (g c) = c := by decide
@[simp] theorem apply_inv_apply : ∀ (g : Ren) (c : Color), g (g⁻¹ c) = c := by decide

end Ren

/-- the sums of consecutive colors, starting from `c` -/
def steps : Color → List Color → List Color
  | _, [] => []
  | c, d :: l => (c + d) :: steps d l

/-- the color sums of the edges round a ring -/
def trace : List Color → List Color
  | [] => []
  | c :: l => steps c (l ++ [c])

theorem trace_cons (c : Color) (l : List Color) : trace (c :: l) = steps c (l ++ [c]) := rfl

theorem steps_map (g : Ren) : ∀ (c : Color) (l : List Color), steps (g c) (l.map g) = (steps c l).map g
  | _, [] => rfl
  | c, d :: l => by simp [steps, steps_map g d l]

theorem trace_map (g : Ren) (l : List Color) : trace (l.map g) = (trace l).map g := by
  cases l with
  | nil => rfl
  | cons c l => simp only [List.map_cons, trace_cons, ← steps_map, List.map_append, List.map_nil]

theorem steps_append (c d : Color) (l m : List Color) :
    steps c (l ++ d :: m) = steps c (l ++ [d]) ++ steps d m := by
  induction l generalizing c with
  | nil => simp [steps]
  | cons a l ih => simp [steps, ih]

@[simp] theorem length_steps (c : Color) (l : List Color) : (steps c l).length = l.length := by
  induction l generalizing c with
  | nil => rfl
  | cons d l ih => simp [steps, ih]

/-- the sums `a i + a (i+1)` for `i = p, …, p+m-1` -/
def seg (a : ℕ → Color) (p : ℕ) : ℕ → List Color
  | 0 => []
  | m + 1 => seg a p m ++ [a (p + m) + a (p + m + 1)]

theorem seg_add (a : ℕ → Color) (p m n : ℕ) : seg a p (m + n) = seg a p m ++ seg a (p + m) n := by
  induction n with
  | zero => simp [seg]
  | succ n ih => rw [← Nat.add_assoc, seg, ih, seg, List.append_assoc, Nat.add_assoc p m n]

theorem seg_congr {a b : ℕ → Color} {p m : ℕ}
    (h : ∀ i < m, a (p + i) + a (p + i + 1) = b (p + i) + b (p + i + 1)) : seg a p m = seg b p m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [seg, seg, ih fun i hi => h i (by omega), h m (by omega)]

theorem steps_eq_seg (a : ℕ → Color) (p : ℕ) : ∀ m, steps (a p) ((List.range m).map fun i => a (p + i + 1)) = seg a p m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, seg, ← steps_eq_seg a p m]
    cases m with
    | zero => simp [steps]
    | succ m =>
      rw [List.range_succ, List.map_append, List.append_assoc]
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      rw [steps_append]
      simp [steps, Nat.add_assoc]

end Fam

import FCT.Riordan.Class
import FCT.Riordan.Twelve
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! # Controls: where the ring equations fail, and small uses -/

namespace FCT.Riordan
open Finset

/-! ## Crossing and nested pairs -/

/-- Two crossing pairs of equal edges: not a plane graph, and the equations notice. -/
def crossing : Fn
  | [x, y, z, t] => if x = 0 ∨ y = 0 ∨ x ≠ z ∨ y ≠ t then 0 else 1
  | _ => 0
example : ∃ w : List K, rot (1, 0) crossing w ≠ 0 := ⟨[(0,1),(0,1),(1,1),(0,1)], by decide +kernel⟩
theorem crossing_not : crossing ∉ Sol 4 := fun h => by
  have := h.2 (1, 0) (by decide) [(0,1),(0,1),(1,1),(0,1)]
  revert this; decide +kernel
/-- Two nested pairs satisfy them. -/
example : (fun w => g [0, 0, 2, 2] w []) ∈ Sol 4 := pl_sol (g_pl 4 _ rfl (by simp [ok]))
/-- With the level steps at height 0 the count would be the Motzkin number: at `n = 3` the cactus formula has one path only. -/
example : riordan 3 = 1 ∧ riordan 1 = 0 := by decide

/-! ## Kempe classes -/

def q (i : ℕ) : Fin 4 := Fin.ofNat 4 i
/-- Control: `K₄` walked round a 4-cycle (the diagonals cross outside the rules). Its colorings are closed under swaps, but the equation fails. -/
theorem crossing_fails : rot (1, 0) (count (univ.filter fun φ : Fin 4 → K => ∀ u v, (⊤ : SimpleGraph (Fin 4)).Adj u v → φ u ≠ φ v) 4 q) [(0, 1), (0, 1), (0, 1), (1, 1)] ≠ 0 := by
  have e : ∀ f : Fn, rot (1, 0) f [(0, 1), (0, 1), (0, 1), (1, 1)] = f [(1, 1), (0, 1), (0, 1), (1, 1)] - (f [(0, 1), (1, 1), (0, 1), (1, 1)] - (f [(0, 1), (0, 1), (1, 1), (1, 1)] - f [(0, 1), (0, 1), (0, 1), (0, 1)])) := by
    intro f; simp [rot, show ((1 : ZMod 2) + 1) = 0 from rfl]
  rw [e]
  have c1 : #{φ : Fin 4 → K | (∀ u v, (⊤ : SimpleGraph (Fin 4)).Adj u v → φ u ≠ φ v) ∧ word 4 q φ = [(1, 1), (0, 1), (0, 1), (1, 1)]} = 0 := by decide +kernel
  have c2 : #{φ : Fin 4 → K | (∀ u v, (⊤ : SimpleGraph (Fin 4)).Adj u v → φ u ≠ φ v) ∧ word 4 q φ = [(0, 1), (1, 1), (0, 1), (1, 1)]} = 4 := by decide +kernel
  have c3 : #{φ : Fin 4 → K | (∀ u v, (⊤ : SimpleGraph (Fin 4)).Adj u v → φ u ≠ φ v) ∧ word 4 q φ = [(0, 1), (0, 1), (1, 1), (1, 1)]} = 0 := by decide +kernel
  have c4 : #{φ : Fin 4 → K | (∀ u v, (⊤ : SimpleGraph (Fin 4)).Adj u v → φ u ≠ φ v) ∧ word 4 q φ = [(0, 1), (0, 1), (0, 1), (0, 1)]} = 0 := by decide +kernel
  simp only [count, filter_filter, c1, c2, c3, c4]; norm_num
theorem crossing_not_outer : ¬ Outer (⊤ : SimpleGraph (Fin 4)) 4 q := fun h => by
  have hc : ((1, 0) : K) ≠ 0 := by decide
  have := class_rot (all_closed (⊤ : SimpleGraph (Fin 4))) h hc [(0, 1), (0, 1), (0, 1), (1, 1)]
  refine crossing_fails (Eq.trans ?_ this)
  congr!

/-- Use: a triangle. -/
def q3 (i : ℕ) : Fin 3 := Fin.ofNat 3 i
theorem triangle_outer : Outer (⊤ : SimpleGraph (Fin 3)) 3 q3 := by
  refine ⟨by decide, fun i j k l h1 h2 h3 h4 P Q => ?_⟩
  have : i = j ∨ j = k ∨ k = l := by omega
  rcases this with rfl | rfl | rfl
  exacts [⟨_, P.start_mem_support, Q.start_mem_support⟩, ⟨_, P.end_mem_support, Q.start_mem_support⟩, ⟨_, P.end_mem_support, Q.end_mem_support⟩]

/-! ## The four-point equations -/

/-- Control: a single word breaks the four-point equations. -/
example : ¬ FourPoint 4 fun w => if w = [(0, 1), (0, 1), (0, 1), (0, 1)] then 1 else 0 := fun h => by
  have := h (1, 0) (by decide) [(0, 1), (0, 1), (0, 1), (0, 1)] rfl (by decide) 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  revert this; decide +kernel
/-- Control: change one value of `bad` and the check fails. -/
example : ¬ (states T1 12).all (fun s => s.ts.length != 4 || evl (fun p => (if s.k = 0 ∧ p = 0 then 1 else 0) + mm s.k (p - s.k) (s.q + s.k - p)) 0 s.W == 0) = true := by decide +kernel

end FCT.Riordan

module

public import FCT.Embed2

@[expose] public section

/-!
# Hub atlas: naming darts near a hub dart, and node-closing facts

`door G x A p`: positions form a tree (`par p < p`); the door of `p` is `e (f^(poff p) (door (par p)))`,
the door of `0` is `x`. A name `(p, a)` is the dart `f^a (door p)`. Facts `(p, a, q, b)` say
`e (name (p, a)) = name (q, b)`. They come from tree edges, symmetry and node closing (`n = e f⁻¹`,
`n³ = 1`); offsets are reduced modulo the known face lengths `lenL`. `real_sound`: a Boolean check
that names every dart of a configuration compatibly gives a realisation.
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function FCT.Dred

universe u

def zget (v : List ℤ) (i : ℕ) : ℤ := v.getD i 0

structure Atlas where
  par : List ℕ
  poff : List ℤ

variable {D : Type u} (G : Map D) (x : D) (A : Atlas)

def door : ℕ → D
  | 0 => x
  | p + 1 => if h : get A.par (p + 1) < p + 1 then
      G.e ((G.f ^ zget A.poff (p + 1)) (door (get A.par (p + 1)))) else x
termination_by p => p

theorem door_succ {p : ℕ} (h : get A.par (p + 1) < p + 1) :
    door G x A (p + 1) = G.e ((G.f ^ zget A.poff (p + 1)) (door G x A (get A.par (p + 1)))) := by
  rw [door]; simp [h]

variable {G x A}

theorem mp_zpow {D : Type u} [Finite D] (g : Perm D) (z : D) (a : ℤ) :
    minimalPeriod g ((g ^ a) z) = minimalPeriod g z := by
  have hN : 0 < orderOf g := (isOfFinOrder_of_finite g).orderOf_pos
  have hz : z ∈ periodicPts g := by
    refine mk_mem_periodicPts hN ?_
    show (⇑g)^[orderOf g] z = z
    rw [← Perm.coe_pow, pow_orderOf_eq_one]; rfl
  have hnn : 0 ≤ a % (orderOf g : ℤ) := Int.emod_nonneg _ (by omega)
  rw [← zpow_mod_orderOf, ← Int.toNat_of_nonneg hnn, zpow_natCast, Perm.coe_pow,
    minimalPeriod_apply_iterate hz]

end FCT.Map

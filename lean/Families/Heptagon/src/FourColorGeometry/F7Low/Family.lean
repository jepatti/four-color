import FourColorGeometry.F7Low.Own
import FourColorGeometry.F7Kempe.F7Join
import FourColorGeometry.F7Low.Shape
/-! # The heptagon family F7: one statement for every hub degree n ≥ 5

`f7At n` is the configuration program of the F7 member with hub degree `n`: `f7Low5`, `f7Low6`, `f7Low7` for
n = 5, 6, 7 (`F7Low.Members`), and `f7Prog (n - 8)` for n ≥ 8.
Assembled from: hubs 5-7 (`F7Low.not_embed_f7_hub5/6/7`, own certificates), odd hubs ≥ 9 (`not_embed_f7`), and the
even hubs (`not_embed_f7_even_all`), passed in as `heven`. -/
namespace FourColor.F7Low
open Hypermap

/-- The F7 member with hub degree `n` does not embed in a minimal counter-example (as a configuration program). -/
def NotEmbedP (cp : CProg) : Prop :=
  ∀ {Dm : Type} [Finite Dm] {Gm : Hypermap Dm} {h : (cpmap cp).Dart → Dm}, Gm.MinimalCounterExample →
    Preembedding (cpmap cp).map Gm h {z | (cpmap cp).map.Kernel (cpmap cp).cpring.reverse z} → False

/-- The program of the F7 member with hub degree `n` (`n ≥ 5`). -/
def f7At : ℕ → CProg
  | 5 => f7Low5.prog
  | 6 => f7Low6.prog
  | 7 => f7Low7.prog
  | n => f7Prog (n - 8)

/-- **Every member `f7At n`, hubs 5..20, has the F7 shape** (`F7Low.Shape`): ring `n + 3`, kernel `n`, a hub with
`n` sides and run (3 ring, heptagon, `n − 4` pentagons), a heptagon with run (3 ring, hub, 3 pentagons). -/
theorem f7At_shape (n : ℕ) (h1 : 5 ≤ n) (h2 : n ≤ 20) : f7Shape (f7At n) n = true := by
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n by omega) with rfl | rfl | rfl | h8
  · exact shape5
  · exact shape6
  · exact shape7
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    exact shape_prog (k + 8) (by omega) h2

theorem f7At_hub (n : ℕ) (hn : 8 ≤ n) : f7At n = f7Prog (n - 8) := by
  match n, hn with
  | k + 8, _ => rfl

/-- **The heptagon family F7 is reducible for every hub degree `n ≥ 5`.** -/
theorem heptagon_every_hub
    (heven : ∀ V : ℕ, NotEmbedP (f7Prog (2 * V))) (n : ℕ) (hn : 5 ≤ n) : NotEmbedP (f7At n) := by
  rcases (show n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n by omega) with rfl | rfl | rfl | h8
  · intro Dm _ Gm h hmin hpre; exact not_embed_f7_hub5 hmin hpre
  · intro Dm _ Gm h hmin hpre; exact not_embed_f7_hub6 hmin hpre
  · intro Dm _ Gm h hmin hpre; exact not_embed_f7_hub7 hmin hpre
  · rw [f7At_hub n h8]
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (n - 8)
    · rw [hk]; exact heven k
    · rw [hk]; intro Dm _ Gm h hmin hpre; exact not_embed_f7 k hmin hpre
end FourColor.F7Low

import FourColorGeometry.F7Low.ShapeN
import FourColorGeometry.F7Low.Family

/-! # The F7 family `f7At n` has the drawn shape at every hub degree `n ≥ 5`

Combines `F7ShapeN.f7Prog_shape` (hubs `n ≥ 8`, all `n`) with `small5/6/7` (hubs 5, 6, 7, by `decide`). -/

namespace FourColor.F7Low

open _root_.List Shape F7ShapeN

/-- **Every member of F7 has the drawn shape** (`n ≥ 5`): ring size `n + 3`, `n` kernel faces; a hub with `n`
sides whose neighbours going round (an induced cycle) are three ring faces, a heptagon, `n − 4` pentagons; a
heptagon whose neighbours going round are three ring faces, the hub, three pentagons. -/
theorem f7At_shape_allN (n : ℕ) (hn : 5 ≤ n) :
    cprsize (f7At n) = n + 3 ∧ cpksize (f7At n) = n ∧
      (∃ h L, HubLink (f7At n) h n L ([0, 0, 0, 7] ++ replicate (n - 4) 5)) ∧
      (∃ s L, HubLink (f7At n) s 7 L [0, 0, 0, n, 5, 5, 5]) := by
  obtain h | h | h | h : n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n := by omega
  · subst h; exact ⟨small_sizes.1, small_sizes.2.1, ⟨_, _, small5.1⟩, ⟨_, _, small5.2⟩⟩
  · subst h; exact ⟨small_sizes.2.2.1, small_sizes.2.2.2.1, ⟨_, _, small6.1⟩, ⟨_, _, small6.2⟩⟩
  · subst h; exact ⟨small_sizes.2.2.2.2.1, small_sizes.2.2.2.2.2, ⟨_, _, small7.1⟩, ⟨_, _, small7.2⟩⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 8 := ⟨n - 8, by omega⟩
    rw [f7At_hub _ h, show j + 8 - 8 = j by omega, show j + 8 - 4 = j + 4 by omega]
    obtain ⟨h1, h2, h3, h4⟩ := f7Prog_shape j
    exact ⟨by rw [h1], by rw [h2], ⟨_, _, h3⟩, ⟨_, _, h4⟩⟩

end FourColor.F7Low


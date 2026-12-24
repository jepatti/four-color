module

public import FCT.Cap.Rot

@[expose] public section

/-! What the hub checks assume about the letters around a hub. -/
namespace FCT.Cap
open FCT.LD FCT.Map

def Letters (n : ℕ) (w : ℕ → ℕ) : Prop := w 0 = n ∧ ∀ p < 1 + 5 * n, 5 ≤ w p ∧ w p ≤ 12

theorem letters_rot {n : ℕ} (hn : 0 < n) {w : ℕ → ℕ} (h : Letters n w) (j : ℕ) :
    Letters n (fun p => w (rotP n j p)) :=
  ⟨by simp [rotP, h.1], fun p hp => h.2 _ (rotP_lt hn j hp)⟩

end FCT.Cap

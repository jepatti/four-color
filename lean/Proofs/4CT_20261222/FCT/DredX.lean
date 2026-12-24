module

public import FCT.Conf
public import FCT.Bulk.Link

@[expose] public section

/-!
# Good ring vectors

A ring vector is good if its colors extend to the kernel faces.
-/

namespace FCT.Dred

/-- The ring colors `v` extend to a coloring of all kernel faces. -/
def Conf.Good (C : Conf) (v : List ℕ) : Prop :=
  ∃ col : List ℕ, col.length = C.nF ∧ (∀ d ∈ col, d < 4) ∧
    (∀ i, i < v.length → get col i = get v i) ∧ C.PairsOK col

theorem enc_lt4 : ∀ v : List ℕ, (∀ d ∈ v, d < 4) → enc v < 4 ^ v.length
  | [], _ => by simp [enc]
  | d :: l, h => by
    have hd : d < 4 := h d (by simp)
    have := enc_lt4 l (fun x hx => h x (by simp [hx]))
    simp only [enc, List.length_cons, pow_succ]
    omega

end FCT.Dred

import FCT.Conf
import FCT.Bulk.Link

/-!
# The reducibility interface used by the reduction theorem

`DRedX C`: no nonempty set of proper ring vectors that is Kempe closed and closed under color
permutations avoids the good vectors. Good means the ring colors extend to the kernel faces
(`Conf.Good`). The per-vector certificate `DRed` implies it (`dredX_of_dred`); so does the bulk
certificate.

Ours; nothing here comes from the Lean port.
-/

namespace FCT.Dred

/-- The ring colors `v` extend to a coloring of all kernel faces. -/
def Conf.Good (C : Conf) (v : List ℕ) : Prop :=
  ∃ col : List ℕ, col.length = C.nF ∧ (∀ d ∈ col, d < 4) ∧
    (∀ i, i < v.length → get col i = get v i) ∧ C.PairsOK col

def DRedX (C : Conf) : Prop :=
  ∀ Λ : List ℕ → Prop, KClosed Λ → FCT.Bulk.PermClosed Λ →
    (∀ v, Λ v → v.length = C.k ∧ (∀ d ∈ v, d < 4) ∧ properV C.k v = true) →
    (∀ v, Λ v → ¬ C.Good v) → ∀ v, ¬ Λ v

theorem enc_lt4 : ∀ v : List ℕ, (∀ d ∈ v, d < 4) → enc v < 4 ^ v.length
  | [], _ => by simp [enc]
  | d :: l, h => by
    have hd : d < 4 := h d (by simp)
    have := enc_lt4 l (fun x hx => h x (by simp [hx]))
    simp only [enc, List.length_cons, pow_succ]
    omega

theorem dredX_of_dred (C : Conf) (hkF : C.k ≤ C.nF) (h : DRed C) : DRedX C := by
  obtain ⟨b0, hinit, hD⟩ := h
  intro Λ hK _ hl hng
  apply hD Λ hK (fun v hv => ⟨(hl v hv).1, (hl v hv).2.1⟩)
  intro v hv
  obtain ⟨h1, h4, hpr⟩ := hl v hv
  have hx : enc v < 4 ^ C.k := h1 ▸ enc_lt4 v h4
  simp only [initChunk, List.all_eq_true, List.mem_range, Nat.zero_add] at hinit
  have := hinit _ hx
  rw [← h1, dec_enc _ h4, h1] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
  rcases this with (h | h) | h
  · rw [hpr] at h; exact absurd h (by simp)
  · exact h
  · exact absurd (C.goodV_sound h h4 (by rw [h1]; exact hkF)) (hng v hv)

end FCT.Dred

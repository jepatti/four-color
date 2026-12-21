import FourColor.Genred.FlipTwoProg
import FourColor.Genred.FlipTransfer

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Two chords of a configuration are contract traces of the twice flipped configuration

Route for the reducers G3, G4.  With both flips far apart and the
twice flipped map presented as a configuration `M₂`, every contract ring trace of `M` in any of
the four contract cases, of a coloring separating both chords, is a contract ring trace of
`M₂` for the pulled-back contract.  This is what turns the four Kempe coclosure obligations of
`not_embed_reducible_flip2_chord_core` into ONE chord certificate for `M₂`.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

namespace Hypermap

variable {M M₂ : PointedMap} {d₁ d₂ : M.Dart}

/-- **Two chords are contract traces of the twice flipped map.** -/
theorem ccRingTrace_of_sep2 (j : HIso M₂.map ((M.map.flip d₁).flip d₂))
    (hcp : M.cpring = M₂.cpring.map j.e)
    (ha : M.map.FlipApart d₁ d₂) (hf₁ : M.map.FlipOK d₁) (hf₂ : M.map.FlipOK d₂)
    (hp : M.map.Plain)
    (ho₁ : d₁ ∉ M.cpring) (ho₁' : M.map.edge d₁ ∉ M.cpring)
    (ho₂ : d₂ ∉ M.cpring) (ho₂' : M.map.edge d₂ ∉ M.cpring)
    {cc₂ : List M₂.Dart}
    (hd₁ : d₁ ∉ M.map.insertE (d₂ :: cc₂.map j.e)) (hd₂ : d₂ ∉ M.map.insertE (cc₂.map j.e))
    {et : List Color}
    (h : M.map.CcRingTraceSep (cc₂.map j.e) M.cpring
            [(M.map.fa1 d₁, M.map.fb1 d₁), (M.map.fa1 d₂, M.map.fb1 d₂)] et ∨
          M.map.CcRingTraceSep (d₁ :: cc₂.map j.e) M.cpring
            [(M.map.fa1 d₁, M.map.fb1 d₁), (M.map.fa1 d₂, M.map.fb1 d₂)] et ∨
          M.map.CcRingTraceSep (d₂ :: cc₂.map j.e) M.cpring
            [(M.map.fa1 d₁, M.map.fb1 d₁), (M.map.fa1 d₂, M.map.fb1 d₂)] et ∨
          M.map.CcRingTraceSep (d₁ :: d₂ :: cc₂.map j.e) M.cpring
            [(M.map.fa1 d₁, M.map.fb1 d₁), (M.map.fa1 d₂, M.map.fb1 d₂)] et) :
    M₂.map.CcRingTrace cc₂ M₂.cpring et := by
  classical
  have hf₂' : (M.map.flip d₁).FlipOK d₂ := ha.flipOK hf₂
  have hp₁ : (M.map.flip d₁).Plain := flip_plain _ _ hp
  set c := cc₂.map j.e with hc
  have hd₁' : d₁ ∉ M.map.insertE c := fun hm => hd₁ (by
    rw [insertE_cons]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
  have hd₂f : d₂ ∉ (M.map.flip d₁).insertE c := by rwa [insertE_flip]
  have hd₂f' : d₂ ∉ (M.map.flip d₁).insertE (d₂ :: c) → False := fun hm => hm (by
    rw [insertE_flip, insertE_cons]; exact List.mem_cons_self ..)
  -- the coloring, forward-flipped twice
  obtain ⟨k, hk, het⟩ : ∃ k : M.Dart → Color,
      ((M.map.flip d₁).flip d₂).CcColoring c
        (flipCol (M.map.flip d₁) d₂ (flipCol M.map d₁ k)) ∧ et = trace (M.cpring.map k) := by
    have step : ∀ k : M.Dart → Color, (∀ p ∈ [(M.map.fa1 d₁, M.map.fb1 d₁),
          (M.map.fa1 d₂, M.map.fb1 d₂)], k p.1 ≠ k p.2) →
        ((M.map.flip d₁).CcColoring c (flipCol M.map d₁ k) ∨
          (M.map.flip d₁).CcColoring (d₂ :: c) (flipCol M.map d₁ k)) →
        ((M.map.flip d₁).flip d₂).CcColoring c
          (flipCol (M.map.flip d₁) d₂ (flipCol M.map d₁ k)) := by
      intro k hsep hcase
      have hne₂ : flipCol M.map d₁ k ((M.map.flip d₁).fa1 d₂)
          ≠ flipCol M.map d₁ k ((M.map.flip d₁).fb1 d₂) := by
        rw [ha.fa1', ha.fb1']
        obtain ⟨x0, x3⟩ := ha.ne_d₁ (x := M.map.fa1 d₂) (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
        obtain ⟨y0, y3⟩ := ha.ne_d₁ (x := M.map.fb1 d₂) (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
        rw [flipCol_other k x0 x3, flipCol_other k y0 y3]
        exact hsep (M.map.fa1 d₂, M.map.fb1 d₂) (by simp)
      rcases hcase with hc1 | hc1
      · exact hf₂'.ccColoring_flip_same hp₁ hc1 hd₂f hne₂
      · exact hf₂'.ccColoring_flip_cons hp₁ hc1 hd₂f hne₂
    rcases h with ⟨k, hk, hsep, het⟩ | ⟨k, hk, hsep, het⟩ | ⟨k, hk, hsep, het⟩ |
        ⟨k, hk, hsep, het⟩
    · exact ⟨k, step k hsep (Or.inl (hf₁.ccColoring_flip_same hp hk hd₁' (hsep (M.map.fa1 d₁, M.map.fb1 d₁) (by simp)))),
        het⟩
    · exact ⟨k, step k hsep (Or.inl (hf₁.ccColoring_flip_cons hp hk hd₁' (hsep (M.map.fa1 d₁, M.map.fb1 d₁) (by simp)))),
        het⟩
    · exact ⟨k, step k hsep (Or.inr (hf₁.ccColoring_flip_same hp hk
        (fun hm => hd₁ hm) (hsep (M.map.fa1 d₁, M.map.fb1 d₁) (by simp)))), het⟩
    · exact ⟨k, step k hsep (Or.inr (hf₁.ccColoring_flip_cons hp hk
        (fun hm => hd₁ hm) (hsep (M.map.fa1 d₁, M.map.fb1 d₁) (by simp)))), het⟩
  -- transport along the isomorphism
  set k₂ := flipCol (M.map.flip d₁) d₂ (flipCol M.map d₁ k) with hk₂
  have key : ∀ y ∈ M.cpring, k₂ y = k y := by
    intro y hy
    have n0 : y ≠ d₁ := fun e => ho₁ (e ▸ hy)
    have n1 : y ≠ M.map.fed d₁ := fun e => ho₁' (by
      rw [show M.map.edge d₁ = M.map.fed d₁ from rfl, ← e]; exact hy)
    have n2 : y ≠ d₂ := fun e => ho₂ (e ▸ hy)
    have n3 : y ≠ (M.map.flip d₁).fed d₂ := fun e => ho₂' (by
      rw [show M.map.edge d₂ = (M.map.flip d₁).fed d₂ from rfl, ← e]; exact hy)
    rw [hk₂, flipCol_other _ n2 n3, flipCol_other _ n0 n1]
  refine ⟨fun x => k₂ (j.e x), j.ccColoring_comp hk, ?_⟩
  have h1 : (M₂.cpring.map j.e).map k₂ = M₂.cpring.map (fun x => k₂ (j.e x)) :=
    List.map_map
  rw [het, ← h1, ← hcp]
  congr 1
  exact (List.map_congr_left key).symm

end Hypermap
end FourColor

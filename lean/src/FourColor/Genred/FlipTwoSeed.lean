import FourColor.Genred.FlipTwoTrace
import FourColor.Genred.PIso

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Composing two flip relations

For the reducers G3, G4 both flipped E-links are diamond diagonals, but under
two different presentations of the same configuration map.  `FlipRel2.comp` chains
`FlipRel M M₁ d₁`, a pointed isomorphism `M₁ ≅ M₁'` and `FlipRel M₁' M₂ e₂` into one relation
between `M` and the twice flipped map, which is what `ccRingTrace_of_sep2` and
`not_embed_reducible_flip2_chord_core` consume.  So the existing diamond seed lemma
(`Seed.progRel`) serves both flips and no new seed isomorphism is needed.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

/-- `M₂` is `M` with the two E-links `d₁`, `d₂` flipped, up to an isomorphism respecting the
reference darts; all four ends are off the ring of `M`. -/
structure FlipRel2 (M M₂ : PointedMap) (d₁ d₂ : M.Dart) where
  iso : HIso M₂.map ((M.map.flip d₁).flip d₂)
  point : iso.e M₂.point = M.point
  ring : M.cpring = M₂.cpring.map iso.e
  off₁ : d₁ ∉ M.cpring
  off₁' : M.map.edge d₁ ∉ M.cpring
  off₂ : d₂ ∉ M.cpring
  off₂' : M.map.edge d₂ ∉ M.cpring

namespace FlipRel2
variable {M M₁ M₁' M₂ : PointedMap} {d₁ : M.Dart}

/-- **Chaining two flips through a change of presentation.** -/
noncomputable def comp (r₁ : FlipRel M M₁ d₁) (p : PIso M₁ M₁') {e₂ : M₁'.Dart}
    (r₂ : FlipRel M₁' M₂ e₂) :
    FlipRel2 M M₂ d₁ ((p.iso.symm.trans r₁.iso).e e₂) := by
  classical
  set q : HIso M₁'.map (M.map.flip d₁) := p.iso.symm.trans r₁.iso with hq
  have hqpoint : q.e M₁'.point = M.point := by
    have : p.iso.symm.e M₁'.point = M₁.point := by
      rw [← p.point]; exact p.iso.symm_apply _
    change r₁.iso.e (p.iso.symm.e M₁'.point) = M.point
    rw [this, r₁.point]
  -- the ring of `M₁'` sits over the ring of `M`
  have hqring : M.cpring = M₁'.cpring.map q.e := by
    have h1 : M₁'.cpring.map q.e = (M₁.cpring.map p.iso.e).map (fun x => r₁.iso.e (p.iso.symm.e x)) := by
      rw [p.map_cpring]; rfl
    rw [h1, List.map_map]
    have h2 : (fun x => r₁.iso.e (p.iso.symm.e x)) ∘ p.iso.e = r₁.iso.e := by
      funext x; change r₁.iso.e (p.iso.symm.e (p.iso.e x)) = _
      rw [p.iso.symm_apply]
    rw [h2, r₁.map_cpring]
  have hoff : ∀ x : M₁'.Dart, q.e x ∈ M.cpring ↔ x ∈ M₁'.cpring := by
    intro x
    rw [hqring]
    exact ⟨fun hm => by
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      rwa [q.e.injective he] at hy, fun hm => List.mem_map.mpr ⟨x, hm, rfl⟩⟩
  refine
    { iso := r₂.iso.trans (q.flipIso e₂)
      point := ?_
      ring := ?_
      off₁ := r₁.off1
      off₁' := r₁.off2
      off₂ := ?_
      off₂' := ?_ }
  · change q.e (r₂.iso.e M₂.point) = M.point
    rw [r₂.point, hqpoint]
  · have h3 : M₂.cpring.map (r₂.iso.trans (q.flipIso e₂)).e
        = (M₂.cpring.map r₂.iso.e).map q.e := by
      rw [List.map_map]; rfl
    rw [h3, r₂.map_cpring, hqring]
  · intro hm
    exact r₂.off1 ((hoff e₂).mp hm)
  · intro hm
    refine r₂.off2 ((hoff (M₁'.map.edge e₂)).mp ?_)
    have : q.e (M₁'.map.edge e₂) = M.map.edge (q.e e₂) := by
      have := q.edge e₂
      rwa [flip_edge] at this
    rwa [this]

end FlipRel2
end FourColor

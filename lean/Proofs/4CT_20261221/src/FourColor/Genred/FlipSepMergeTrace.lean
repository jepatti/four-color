import FourColor.Genred.FlipSepMergeEmbed
import FourColor.Genred.FlipTwoTrace

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# A separating chord and a merge are contract traces of the twice flipped configuration

Route for the reducers G3, G4.  `M₂` presents `M` with the E-link
`m` flipped first and the E-link `s` flipped second.  Every contract ring trace of `M`, in any
of the four contract cases `[]`, `[s]`, `[m]`, `[s, m]`, of a coloring that separates the two
new neighbours at `s` and gives the two new neighbours at `m` the same color, is a contract
ring trace of `M₂` for a contract whose edge closure is the flipped E-link `m`.  This turns the
four Kempe coclosure obligations of `not_embed_reducible_flip_sep_merge_K` into ONE ordinary
contract check for `M₂`.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

namespace Hypermap

/-- A contract coloring only depends on the edge closure of the contract. -/
theorem CcColoring.congr {D : Type*} {G : Hypermap D} {cc cc' : List D} {k : D → Color}
    (hk : G.CcColoring cc k) (h : ∀ x, x ∈ G.insertE cc ↔ x ∈ G.insertE cc') :
    G.CcColoring cc' k :=
  ⟨fun x => (hk.edge x).trans (h x), hk.face⟩

/-- `FlipApart` is symmetric. -/
theorem FlipApart.symm {D : Type*} {G : Hypermap D} {a b : D} (h : G.FlipApart a b) :
    G.FlipApart b a := fun x hx y hy => (h y hy x hx).symm

variable {M M₂ : PointedMap} {m s : M.Dart}

/-- **A chord and a merge are contract traces of the twice flipped map.** -/
theorem ccRingTrace_of_sep_merge (j : HIso M₂.map ((M.map.flip m).flip s))
    (hcp : M.cpring = M₂.cpring.map j.e)
    (ha : M.map.FlipApart m s) (hfm : M.map.FlipOK m) (hfs : M.map.FlipOK s)
    (hp : M.map.Plain)
    (hom : m ∉ M.cpring) (hom' : M.map.edge m ∉ M.cpring)
    (hos : s ∉ M.cpring) (hos' : M.map.edge s ∉ M.cpring)
    {cc₂ : List M₂.Dart}
    (hcc : ∀ x, x ∈ M.map.insertE (cc₂.map j.e) ↔ x ∈ M.map.insertE [m])
    {et : List Color}
    (h : M.map.CcRingTraceP [] M.cpring (M.map.SepMerge s m) et ∨
          M.map.CcRingTraceP [s] M.cpring (M.map.SepMerge s m) et ∨
          M.map.CcRingTraceP [m] M.cpring (M.map.SepMerge s m) et ∨
          M.map.CcRingTraceP [s, m] M.cpring (M.map.SepMerge s m) et) :
    M₂.map.CcRingTrace cc₂ M₂.cpring et := by
  classical
  have hfs' : (M.map.flip m).FlipOK s := ha.flipOK hfs
  have hp₁ : (M.map.flip m).Plain := flip_plain _ _ hp
  have hsm : s ≠ m := (ha s (by simp [flipSupp]) m (by simp [flipSupp]))
  have hsm' : s ≠ M.map.edge m := (ha s (by simp [flipSupp]) (M.map.fed m) (by simp [flipSupp]))
  have hsf : s ∉ (M.map.flip m).insertE [m] := by
    rw [insertE_flip]; simp [insertE_cons, hsm, hsm']
  obtain ⟨k, hk, het⟩ : ∃ k : M.Dart → Color,
      ((M.map.flip m).flip s).CcColoring [m]
        (flipCol (M.map.flip m) s (flipCol M.map m k)) ∧ et = trace (M.cpring.map k) := by
    have step : ∀ k : M.Dart → Color, k (M.map.fa1 s) ≠ k (M.map.fb1 s) →
        ((M.map.flip m).CcColoring [m] (flipCol M.map m k) ∨
          (M.map.flip m).CcColoring (s :: [m]) (flipCol M.map m k)) →
        ((M.map.flip m).flip s).CcColoring [m]
          (flipCol (M.map.flip m) s (flipCol M.map m k)) := by
      intro k hsep hcase
      have hne₂ : flipCol M.map m k ((M.map.flip m).fa1 s)
          ≠ flipCol M.map m k ((M.map.flip m).fb1 s) := by
        rw [ha.fa1', ha.fb1']
        obtain ⟨x0, x3⟩ := ha.ne_d₁ (x := M.map.fa1 s) (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
        obtain ⟨y0, y3⟩ := ha.ne_d₁ (x := M.map.fb1 s) (by simp [flipSupp, fa1, fa2, fed, fb1, fb2])
        rw [flipCol_other k x0 x3, flipCol_other k y0 y3]
        exact hsep
      rcases hcase with hc1 | hc1
      · exact hfs'.ccColoring_flip_same hp₁ hc1 hsf hne₂
      · exact hfs'.ccColoring_flip_cons hp₁ hc1 hsf hne₂
    have swap : ∀ {k' : M.Dart → Color}, (M.map.flip m).CcColoring (m :: [s]) k' →
        (M.map.flip m).CcColoring (s :: [m]) k' := fun hk' => hk'.congr (fun x => by
      simp only [insertE_cons, insertE_nil, List.mem_cons, List.not_mem_nil, or_false]; tauto)
    rcases h with ⟨k, hk, ⟨hsep, heq⟩, het⟩ | ⟨k, hk, ⟨hsep, heq⟩, het⟩ |
        ⟨k, hk, ⟨hsep, heq⟩, het⟩ | ⟨k, hk, ⟨hsep, heq⟩, het⟩
    · exact ⟨k, step k hsep (Or.inl (hfm.ccColoring_flip_merge_same hp hk heq)), het⟩
    · exact ⟨k, step k hsep (Or.inr (swap (hfm.ccColoring_flip_merge_same hp hk heq))), het⟩
    · exact ⟨k, step k hsep (Or.inl (hfm.ccColoring_flip_merge_cons hp hk heq)), het⟩
    · have hk' : M.map.CcColoring (m :: [s]) k := hk.congr (fun x => by
        simp only [insertE_cons, insertE_nil, List.mem_cons, List.not_mem_nil, or_false]; tauto)
      exact ⟨k, step k hsep (Or.inr (swap (hfm.ccColoring_flip_merge_cons hp hk' heq))), het⟩
  set k₂ := flipCol (M.map.flip m) s (flipCol M.map m k) with hk₂
  have key : ∀ y ∈ M.cpring, k₂ y = k y := by
    intro y hy
    have n0 : y ≠ m := fun e => hom (e ▸ hy)
    have n1 : y ≠ M.map.fed m := fun e => hom' (by
      rw [show M.map.edge m = M.map.fed m from rfl, ← e]; exact hy)
    have n2 : y ≠ s := fun e => hos (e ▸ hy)
    have n3 : y ≠ (M.map.flip m).fed s := fun e => hos' (by
      rw [show M.map.edge s = (M.map.flip m).fed s from rfl, ← e]; exact hy)
    rw [hk₂, flipCol_other _ n2 n3, flipCol_other _ n0 n1]
  have hk' : ((M.map.flip m).flip s).CcColoring (cc₂.map j.e) k₂ := hk.congr (fun x => by
    rw [insertE_flip, insertE_flip, insertE_flip, insertE_flip]; exact (hcc x).symm)
  refine ⟨fun x => k₂ (j.e x), j.ccColoring_comp hk', ?_⟩
  have h1 : (M₂.cpring.map j.e).map k₂ = M₂.cpring.map (fun x => k₂ (j.e x)) :=
    List.map_map
  rw [het, ← h1, ← hcp]
  congr 1
  exact (List.map_congr_left key).symm

end Hypermap
end FourColor

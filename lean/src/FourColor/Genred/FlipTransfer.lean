import FourColor.Genred.FlipSeed
import FourColor.Genred.FlipForward
import FourColor.Genred.FlipChordReduce

set_option autoImplicit false

/-!
# Chord traces of a configuration are contract traces of the flipped configuration

Step A5/ of the chord-reducer routeA6 (first half).  With `FlipRel M Mf d`, every
contract ring trace of `M` for `d :: cc` or `cc` whose coloring separates the two faces joined
by the new E-link is a contract ring trace of `Mf` for the pulled-back contract.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

namespace Hypermap.HIso
variable {D D' : Type*} {G : Hypermap D} {G' : Hypermap D'}

theorem insertE_map (i : HIso G G') (p : List D) :
    G'.insertE (p.map i.e) = (G.insertE p).map i.e := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [ih, i.edge]

/-- A contract coloring pulls back along an isomorphism. -/
theorem ccColoring_comp (i : HIso G G') {cc : List D} {k : D' → Color}
    (hk : G'.CcColoring (cc.map i.e) k) : G.CcColoring cc (fun x => k (i.e x)) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · change k (i.e (G.edge x)) = k (i.e x) ↔ _
    rw [i.edge, hk.edge, i.insertE_map]
    exact ⟨fun hm => by
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
      rwa [← i.e.injective e], fun hm => List.mem_map.mpr ⟨x, hm, rfl⟩⟩
  · change k (i.e (G.face x)) = k (i.e x)
    rw [i.face, hk.face]

end Hypermap.HIso

namespace FlipRel
variable {M Mf : PointedMap} {d : M.Dart}

/-- **Chord traces are contract traces of the flipped map.**  `ccf` is a contract of `Mf`;
its image `cc` in `M` does not contain the flipped E-link. -/
theorem ccRingTrace_of_ne (r : FlipRel M Mf d) (hflip : M.map.FlipOK d) (hp : M.map.Plain)
    {ccf : List Mf.Dart} (hd : d ∉ M.map.insertE (ccf.map r.iso.e)) {et : List Color}
    (h : M.map.CcRingTraceNe (d :: ccf.map r.iso.e) M.cpring (M.map.node d)
          (M.map.node (M.map.edge d)) et ∨
        M.map.CcRingTraceNe (ccf.map r.iso.e) M.cpring (M.map.node d)
          (M.map.node (M.map.edge d)) et) :
    Mf.map.CcRingTrace ccf Mf.cpring et := by
  -- the forward-flipped coloring
  obtain ⟨k, hk', het⟩ : ∃ k, (M.map.flip d).CcColoring (ccf.map r.iso.e) (flipCol M.map d k) ∧
      et = trace (M.cpring.map k) := by
    rcases h with ⟨k, hk, hne, het⟩ | ⟨k, hk, hne, het⟩
    · exact ⟨k, hflip.ccColoring_flip_cons hp hk hd hne, het⟩
    · exact ⟨k, hflip.ccColoring_flip_same hp hk hd hne, het⟩
  refine ⟨fun x => flipCol M.map d k (r.iso.e x), r.iso.ccColoring_comp hk', ?_⟩
  rw [het, ← r.map_cpring, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  have hx' : r.iso.e x ∈ M.cpring := by
    rw [← r.map_cpring]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have n0 : r.iso.e x ≠ d := fun e => r.off1 (by rw [← e]; exact hx')
  have n1 : r.iso.e x ≠ M.map.fed d := fun e => r.off2 (by
    change M.map.fed d ∈ M.cpring; rw [← e]; exact hx')
  exact (flipCol_other k n0 n1).symm

end FlipRel
end FourColor

import FourColor.Genred.FlipCtr
import FourColor.Genred.FlipChord

set_option autoImplicit false

/-!
# The two faces joined by the flipped edge are different

If `G.flip d` is bridgeless, the faces of `node d` and `node (edge d)` in `G` are different:
after the flip they are the two sides of the E-link at `d`.  For a configuration program the
flipped map is the configuration map of the flipped program, which is bridgeless.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

namespace Hypermap.HIso
variable {D D' : Type*} {G : Hypermap D} {G' : Hypermap D'}

theorem face_pow (i : HIso G G') (x : D) (n : ℕ) :
    i.e ((G.face ^ n) x) = (G'.face ^ n) (i.e x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, i.face, ih]

theorem cface [Finite D] (i : HIso G G') {x y : D} (h : G.CFace x y) :
    G'.CFace (i.e x) (i.e y) := by
  obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq h
  exact ⟨(n : ℤ), by rw [zpow_natCast, ← i.face_pow, hn]⟩

/-- Bridgelessness goes across an isomorphism. -/
theorem bridgeless [Finite D'] (i : HIso G G') (h : G.Bridgeless) : G'.Bridgeless := by
  intro x hx
  have := i.symm.cface hx
  have e : i.symm.e (G'.edge x) = G.edge (i.symm.e x) := i.symm.edge x
  rw [e] at this
  exact h _ this

end Hypermap.HIso

namespace Hypermap
variable {D : Type*} [DecidableEq D] [Fintype D] {G : Hypermap D} {d : D}

/-- **The apex faces of a flip are different** when the flipped map is bridgeless. -/
theorem FlipOK.not_cface_apex (h : G.FlipOK d) (hp : G.Plain) (hb : (G.flip d).Bridgeless) :
    ¬ G.CFace (G.node d) (G.node (G.edge d)) := by
  intro hc
  have F := h
  obtain ⟨-, -, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := F
  have hc' : (G.flip d).CFace (G.fa1 d) (G.fb1 d) :=
    (h.cface_iff hp (Ne.symm h1) h7 (Ne.symm h4) (Ne.symm h13)).mpr hc
  have c1 : (G.flip d).CFace d (G.fa1 d) := ⟨1, by rw [zpow_one]; exact h.flip_face_d hp⟩
  have c2 : (G.flip d).CFace (G.fed d) (G.fb1 d) := ⟨1, by rw [zpow_one]; exact h.flip_face_ed⟩
  exact hb d ((c1.trans hc').trans c2.symm)

end Hypermap

namespace Seed

/-- **`hcf` for every configuration program on the diamond**: the faces at the two ends of the
seed diagonal are different in K. -/
theorem not_cface_apex (cp1 : CProg) (h : ∀ s ∈ cp1, s.IsConfig) :
    ¬ (cpmap (cp1.reverseAux [.Y, .Y])).map.CFace
      ((cpmap (cp1.reverseAux [.Y, .Y])).map.node (injcp cp1 [.Y, .Y] dg))
      ((cpmap (cp1.reverseAux [.Y, .Y])).map.node
        ((cpmap (cp1.reverseAux [.Y, .Y])).map.edge (injcp cp1 [.Y, .Y] dg))) := by
  have hcub : ∀ {seed : CProg}, CubicProg seed → CubicProg (cp1.reverseAux seed) := by
    intro seed hs
    rw [List.reverseAux_eq]
    intro s hm
    rcases List.mem_append.mp hm with hm | hm
    · exact (h s (List.mem_reverse.mp hm)).isCubic
    · exact hs s hm
  have hY : CubicProg [.Y, .Y] := by intro s hs; simp at hs; subst hs; trivial
  have hR : CubicProg [.R 3, .Y, .Y] := by
    intro s hs; simp at hs; rcases hs with rfl | rfl <;> trivial
  haveI : Fintype (cpmap (cp1.reverseAux [.Y, .Y])).Dart := Fintype.ofFinite _
  exact (flipOK_prog cp1 h).not_cface_apex (cpmap_plain (hcub hY))
    ((progRel cp1 h).iso.bridgeless (cpmap_bridgeless (hcub hR)))

end Seed
end FourColor

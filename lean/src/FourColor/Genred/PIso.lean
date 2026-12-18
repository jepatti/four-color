import FourColor.Genred.FlipApex

set_option autoImplicit false

/-!
# Pointed isomorphisms of configuration maps

A pointed isomorphism (an `HIso` that carries the reference dart to the reference dart) is kept
by every configuration step.  The triangle `cpmap [Y]` has its rotations as pointed
isomorphisms `cpmap [R k, Y] ≅ cpmap [Y]`, so the SAME program run on the seed `[Y, R 2, Y]`
(base edge on the diagonal of the diamond) and on `[Y, Y]` (base edge on a side) gives
pointed-isomorphic configuration maps.  Embeddability data and preembeddings go across.
-/

namespace FourColor
open Equiv Equiv.Perm Hypermap

/-- A pointed isomorphism of pointed maps. -/
structure PIso (M M' : PointedMap) where
  iso : HIso M.map M'.map
  point : iso.e M.point = M'.point

namespace PIso
variable {M M' : PointedMap}

noncomputable def ecpU (i : PIso M M') : PIso M.ecpU M'.ecpU where
  iso := i.iso.ecpU i.point
  point := rfl

noncomputable def ecpN (i : PIso M M') : PIso M.ecpN M'.ecpN where
  iso := i.iso.ecpN i.point
  point := rfl

noncomputable def ecpY (i : PIso M M') : PIso M.ecpY M'.ecpY := i.ecpU.ecpN
noncomputable def ecpH (i : PIso M M') : PIso M.ecpH M'.ecpH := i.ecpY.ecpN

noncomputable def ecpR (i : PIso M M') (n : ℕ) : PIso (M.ecpR n) (M'.ecpR n) where
  iso := i.iso
  point := by
    change i.iso.e ((M.map.node⁻¹ ^ n) M.point) = (M'.map.node⁻¹ ^ n) M'.point
    induction n with
    | zero => simpa using i.point
    | succ n ih => rw [pow_succ', Perm.mul_apply, i.iso.node_inv, ih, pow_succ', Perm.mul_apply]

/-- One configuration step keeps a pointed isomorphism. -/
noncomputable def step {cp cp' : CProg} :
    (s : CpStep) → s.IsConfig → PIso (cpmap cp) (cpmap cp') → PIso (cpmap (s :: cp)) (cpmap (s :: cp'))
  | .R n, _, i => i.ecpR n
  | .Y, _, i => i.ecpY
  | .H, _, i => i.ecpH
  | .R', h, _ => absurd h (by simp [CpStep.IsConfig])
  | .U, h, _ => absurd h (by simp [CpStep.IsConfig])
  | .K, h, _ => absurd h (by simp [CpStep.IsConfig])
  | .A, h, _ => absurd h (by simp [CpStep.IsConfig])

/-- A configuration program (in running order) keeps a pointed isomorphism. -/
noncomputable def run : (cp1 : CProg) → (∀ s ∈ cp1, s.IsConfig) → {cp cp' : CProg} →
    PIso (cpmap cp) (cpmap cp') → PIso (cpmap (cp1.reverseAux cp)) (cpmap (cp1.reverseAux cp'))
  | [], _, _, _, i => i
  | s :: cp1, h, _, _, i =>
      run cp1 (fun t ht => h t (List.mem_cons_of_mem _ ht)) (i.step s (h s (List.mem_cons_self ..)))

/-- The isomorphism carries the ring onto the ring. -/
theorem map_cpring (i : PIso M M') : M.cpring.map i.iso.e = M'.cpring := by
  change (orbitList M.map.node⁻¹ (M.map.node M.point)).map i.iso.e = _
  rw [orbitList_map i.iso.e i.iso.e.injective (fun z => i.iso.node_inv z), i.iso.node, i.point]
  rfl

end PIso

/-! ### What an isomorphism preserves -/

namespace Hypermap.HIso
variable {D D' : Type*} [Finite D] [Finite D'] {G : Hypermap D} {G' : Hypermap D'}

theorem symm_apply (i : HIso G G') (x : D) : i.symm.e (i.e x) = x := i.e.symm_apply_apply x
theorem apply_symm (i : HIso G G') (x : D') : i.e (i.symm.e x) = x := i.e.apply_symm_apply x

theorem cface_iff (i : HIso G G') {x y : D} : G'.CFace (i.e x) (i.e y) ↔ G.CFace x y :=
  ⟨fun h => by simpa [symm_apply] using i.symm.cface h, i.cface⟩

theorem arity (i : HIso G G') (x : D) : G'.arity (i.e x) = G.arity x := by
  unfold Hypermap.arity
  rw [Function.minimalPeriod_eq_minimalPeriod_iff]
  intro n
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, Perm.iterate_eq_pow]
  rw [← i.face_pow]
  exact i.e.apply_eq_iff_eq

theorem rlink_iff (i : HIso G G') {x y : D} : G'.Rlink (i.e x) (i.e y) ↔ G.Rlink x y := by
  unfold Hypermap.Rlink
  rw [← i.edge, i.cface_iff]

theorem adj_iff (i : HIso G G') {x y : D} : G'.Adj (i.e x) (i.e y) ↔ G.Adj x y := by
  constructor
  · rintro ⟨z, h1, h2⟩
    refine ⟨i.symm.e z, ?_, ?_⟩
    · rw [← i.cface_iff, apply_symm]; exact h1
    · rw [← i.rlink_iff, apply_symm]; exact h2
  · rintro ⟨z, h1, h2⟩
    exact ⟨i.e z, i.cface_iff.mpr h1, i.rlink_iff.mpr h2⟩

theorem fband_iff (i : HIso G G') {p : List D} {x : D} :
    G'.Fband (p.map i.e) (i.e x) ↔ G.Fband p x := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact ⟨z, hz, i.cface_iff.mp h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨i.e y, List.mem_map.mpr ⟨y, hy, rfl⟩, i.cface_iff.mpr h⟩

theorem kernel_iff (i : HIso G G') {p : List D} {x : D} :
    G'.Kernel (p.map i.e) (i.e x) ↔ G.Kernel p x := not_congr i.fband_iff

/-- A preembedding goes across an isomorphism of its source. -/
theorem preembedding (i : HIso G G') {Dm : Type*} {Gm : Hypermap Dm} {f : D → Dm}
    {A : Set D} {A' : Set D'} (hA : ∀ x, i.e x ∈ A' ↔ x ∈ A)
    (h : Preembedding G Gm f A) : Preembedding G' Gm (f ∘ i.symm.e) A' := by
  have hA' : ∀ x', x' ∈ A' → i.symm.e x' ∈ A := fun x' hx => (hA _).mp (by rwa [apply_symm])
  have hec : ∀ z, EdgeCentral G Gm f z → EdgeCentral G' Gm (f ∘ i.symm.e) (i.e z) := by
    intro z hz
    change f (i.symm.e (G'.edge (i.e z))) = Gm.edge (f (i.symm.e (i.e z)))
    rw [← i.edge, symm_apply, symm_apply]; exact hz
  have hec' : ∀ z', EdgeCentral G' Gm (f ∘ i.symm.e) z' → EdgeCentral G Gm f (i.symm.e z') := by
    intro z' hz
    change f (G.edge (i.symm.e z')) = Gm.edge (f (i.symm.e z'))
    rw [← i.symm.edge]; exact hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x' hx
    change f (i.symm.e (G'.face x')) = Gm.face (f (i.symm.e x'))
    rw [i.symm.face]; exact h.face _ (hA' x' hx)
  · intro x' hx
    change Gm.arity (f (i.symm.e x')) = G'.arity x'
    rw [h.arity _ (hA' x' hx), ← i.arity, apply_symm]
  · intro x' hx
    obtain ⟨z, hz1, hz2⟩ := h.cover _ (hA' x' hx)
    refine ⟨i.e z, ?_, hec z hz2⟩
    have := i.cface_iff.mpr hz1
    rwa [apply_symm] at this
  · intro x' hx y' hy
    obtain ⟨p, hp1, hp2⟩ := h.rlinked (i.symm.e x') ⟨hA' x' hx.1, hec' x' hx.2⟩
      (i.symm.e y') ⟨hA' y' hy.1, hec' y' hy.2⟩
    refine ⟨p.map i.e, ?_, ?_⟩
    · have hm : G'.node (G'.face x') :: (p.map i.e ++ [y'])
          = (G.node (G.face (i.symm.e x')) :: (p ++ [i.symm.e y'])).map i.e := by
        simp [i.node, i.face, apply_symm]
      rw [hm, List.isChain_map]
      exact hp1.imp fun a b hab => i.rlink_iff.mpr hab
    · intro z' hz'
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
      exact ⟨(hA z).mpr (hp2 z hz).1, hec z (hp2 z hz).2⟩

/-- Radius two goes across an isomorphism. -/
theorem radius2 (i : HIso G G') {A : Set D} {A' : Set D'} (hA : ∀ x, i.e x ∈ A' ↔ x ∈ A)
    (h : G.Radius2 A) : G'.Radius2 A' := by
  obtain ⟨x, hx, H⟩ := h
  refine ⟨i.e x, (hA x).mpr hx, fun y' hy' => ?_⟩
  obtain ⟨z, hz, h1, h2⟩ := H (i.symm.e y') ((hA _).mp (by rwa [apply_symm]))
  refine ⟨i.e z, (hA z).mpr hz, i.adj_iff.mpr h1, ?_⟩
  have := i.adj_iff.mpr h2
  rwa [apply_symm] at this

end Hypermap.HIso

namespace PIso
variable {M M' : PointedMap}

theorem kernel_iff (i : PIso M M') (x : M.Dart) :
    i.iso.e x ∈ {z | M'.map.Kernel M'.cpring.reverse z} ↔ x ∈ {z | M.map.Kernel M.cpring.reverse z} := by
  change M'.map.Kernel M'.cpring.reverse (i.iso.e x) ↔ M.map.Kernel M.cpring.reverse x
  rw [← i.map_cpring, ← List.map_reverse]
  exact i.iso.kernel_iff

/-- **A preembedding of the kernel goes across a pointed isomorphism.** -/
theorem preembedding (i : PIso M M') {Dm : Type*} {Gm : Hypermap Dm} {f : M.Dart → Dm}
    (h : Preembedding M.map Gm f {z | M.map.Kernel M.cpring.reverse z}) :
    Preembedding M'.map Gm (f ∘ i.iso.symm.e) {z | M'.map.Kernel M'.cpring.reverse z} :=
  i.iso.preembedding i.kernel_iff h

end PIso

/-- **Embeddability goes across a pointed isomorphism of configuration maps.** -/
theorem PIso.embeddable {cp cp' : CProg} (hcp : ConfigProg cp') (i : PIso (cpmap cp) (cpmap cp'))
    (h : (cpmap cp).map.Embeddable (cpmap cp).cpring.reverse) :
    (cpmap cp').map.Embeddable (cpmap cp').cpring.reverse := by
  have hcub : CubicProg cp' := hcp.cubicProg
  have hUr : (cpmap cp').map.Simple (cpmap cp').cpring :=
    (Hypermap.simple_append.mp (cpmap_simple hcp)).1
  have hqc : (cpmap cp').map.CubicOn {x | x ∉ (cpmap cp').cpring} := cpmap_cubic hcub
  refine ⟨⟨⟨⟨⟨cpmap_plain hcub, ⟨?_, ?_⟩⟩,
    Hypermap.isCyclicChain_reverse_cpring, ?_⟩, cpmap_connected hcub⟩,
    Hypermap.simple_reverse.mpr hUr, cpmap_planar hcub, cpmap_bridgeless hcub⟩,
    ?_, i.iso.radius2 i.kernel_iff h.kernel⟩
  · exact fun x hx => hqc.node_node_node x fun hc => hx (List.mem_reverse.mpr hc)
  · exact fun x hx => hqc.node_ne x fun hc => hx (List.mem_reverse.mpr hc)
  · exact List.nodup_reverse.mpr Hypermap.nodup_cpring
  · intro x' hx'
    rw [← i.map_cpring, ← List.map_reverse] at hx'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
    have := h.ringArity x hx
    unfold Hypermap.GoodRingArity at this ⊢
    rwa [i.iso.arity]

/-- **Non-embedding goes back along a pointed isomorphism**: if the configuration map of `cp'`
embeds in no minimal counterexample (stated for all preembeddings), neither does that of `cp`. -/
theorem PIso.not_embed {cp cp' : CProg} (hcp : ConfigProg cp') (i : PIso (cpmap cp) (cpmap cp'))
    {Dm : Type*} {Gm : Hypermap Dm}
    (H : ∀ h' : (cpmap cp').Dart → Dm, (cpmap cp').map.Embeddable (cpmap cp').cpring.reverse →
      Preembedding (cpmap cp').map Gm h' {z | (cpmap cp').map.Kernel (cpmap cp').cpring.reverse z} →
      False)
    {h : (cpmap cp).Dart → Dm} (hemb : (cpmap cp).map.Embeddable (cpmap cp).cpring.reverse)
    (hpre : Preembedding (cpmap cp).map Gm h {z | (cpmap cp).map.Kernel (cpmap cp).cpring.reverse z}) :
    False :=
  H _ (i.embeddable hcp hemb) (i.preembedding hpre)

/-! ### The seed: the rotations of the triangle -/

namespace Seed

theorem GT_edge (u : D2) : GT.edge u = match u with
    | .X => .Xe | .Xe => .X | .icp .X => .icp .Xe | .icp .Xe => .icp .X
    | .icp (.icp b) => .icp (.icp (!b)) := by
  rcases u with _ | _ | (_ | _ | b) <;> rfl

/-- The rotation of the triangle that brings the reference dart of `[R 2, Y]` to that of `[Y]`. -/
def rFun : D2 → D2
  | .icp .Xe => .X
  | .icp (.icp true) => .icp .Xe
  | .X => .icp (.icp true)
  | .Xe => .icp (.icp false)
  | .icp .X => .Xe
  | .icp (.icp false) => .icp .X

def rInv : D2 → D2
  | .X => .icp .Xe
  | .icp .Xe => .icp (.icp true)
  | .icp (.icp true) => .X
  | .icp (.icp false) => .Xe
  | .Xe => .icp .X
  | .icp .X => .icp (.icp false)

def rEquiv : D2 ≃ D2 where
  toFun := rFun
  invFun := rInv
  left_inv u := by rcases u with _ | _ | (_ | _ | (_ | _)) <;> rfl
  right_inv u := by rcases u with _ | _ | (_ | _ | (_ | _)) <;> rfl

noncomputable def triIso : HIso GT GT where
  e := rEquiv
  edge u := by
    change rFun (GT.edge u) = GT.edge (rFun u)
    simp only [GT_edge]
    rcases u with _ | _ | (_ | _ | (_ | _)) <;> rfl
  node u := by
    change rFun (GT.node u) = GT.node (rFun u)
    simp only [GT_node]
    rcases u with _ | _ | (_ | _ | (_ | _)) <;> rfl

theorem ecpRPoint_two {D : Type*} {G : Hypermap D} {x y : D}
    (h : G.node (G.node y) = x) : G.ecpRPoint x 2 = y := by
  unfold Hypermap.ecpRPoint
  rw [← h]
  simp [pow_succ]

/-- The triangle rotated by two is the triangle, as pointed maps. -/
noncomputable def triPIso : PIso (cpmap [.R 2, .Y]) (cpmap [.Y]) where
  iso := triIso
  point := by
    have : (cpmap [.Y]).map.ecpRPoint (cpmap [.Y]).point 2 = (.icp .Xe : D2) :=
      ecpRPoint_two (G := GT) (x := (.X : D2)) (by simp only [GT_node]; rfl)
    change rFun ((cpmap [.Y]).map.ecpRPoint (cpmap [.Y]).point 2) = .X
    rw [this]; rfl

/-- **Same program, two seeds**: on `[Y, R 2, Y]` (base edge on the diagonal) and on `[Y, Y]`
(base edge on a side) a configuration program builds pointed-isomorphic maps. -/
noncomputable def diagPIso (cp1 : CProg) (h : ∀ s ∈ cp1, s.IsConfig) :
    PIso (cpmap (cp1.reverseAux [.Y, .R 2, .Y])) (cpmap (cp1.reverseAux [.Y, .Y])) :=
  (triPIso.step .Y trivial).run cp1 h

/-- The same for the flipped programs. -/
noncomputable def diagPIsoF (cp1 : CProg) (h : ∀ s ∈ cp1, s.IsConfig) :
    PIso (cpmap (cp1.reverseAux [.R 3, .Y, .R 2, .Y])) (cpmap (cp1.reverseAux [.R 3, .Y, .Y])) :=
  ((triPIso.step .Y trivial).step (.R 3) trivial).run cp1 h

theorem configProg_YY (cp1 : CProg) (h : ∀ s ∈ cp1, s.IsConfig) :
    ConfigProg (cp1.reverseAux [.Y, .Y]) := by
  refine ⟨fun s hs => ?_, ?_⟩
  · rw [List.reverseAux_eq, List.mem_append, List.mem_reverse] at hs
    rcases hs with hs | hs
    · exact h s hs
    · have : s = .Y := by simpa using hs
      subst this; trivial
  · rw [List.reverseAux_eq]; simp

/-- **Change of seed for a non-embedding theorem**, in configuration form: a theorem for the
program on `[Y, Y]` (where the flip machinery lives) gives the same for the program on
`[Y, R 2, Y]` (whose quiz is rooted at the flipped edge).  Contract and symmetry flag are free. -/
theorem not_embed_diag (cp1 : CProg) (h1 : ∀ s ∈ cp1, s.IsConfig) (cf cf' : Config)
    (hcf : cf.prog = cp1.reverseAux [.Y, .Y]) (hcf' : cf'.prog = cp1.reverseAux [.Y, .R 2, .Y])
    {Dm : Type*} {Gm : Hypermap Dm}
    (H : ∀ h' : (cfmap cf).Dart → Dm, (cfmap cf).map.Embeddable (cfring cf) →
      Preembedding (cfmap cf).map Gm h' {z | (cfmap cf).map.Kernel (cfring cf) z} → False)
    {h : (cfmap cf').Dart → Dm} (hemb : (cfmap cf').map.Embeddable (cfring cf'))
    (hpre : Preembedding (cfmap cf').map Gm h {z | (cfmap cf').map.Kernel (cfring cf') z}) :
    False := by
  obtain ⟨b, idx, p⟩ := cf
  obtain ⟨b', idx', p'⟩ := cf'
  simp only at hcf hcf'
  subst hcf hcf'
  exact PIso.not_embed (configProg_YY cp1 h1) (diagPIso cp1 h1) H hemb hpre

end Seed
end FourColor

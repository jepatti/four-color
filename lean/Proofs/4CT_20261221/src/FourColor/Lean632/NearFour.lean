-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- The port follows Gonthier and Werner's Coq proof (CeCILL-B); see LICENSE for the credit.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Lean632.RingApart

/-!
# Ring faces that stay apart (Lemma A, inner distance four)

`RingApart` keeps two faces of a configuration apart in a minimal
counter-example when they are at inner distance two or three.  Here the same
holds at inner distance four: faces `a` and `b` with kernel faces `k`, `m`, `n`
such that `a ~ k ~ m ~ n ~ b` (`~` = adjacent).

If `a` and `b` had one image `A`, then `A, k, m, n` (images) would be a ring of
four faces in the minimal counter-example.  Such a ring has a chord
(`cross_adj'`, the port's private `cross_adj`, copied):

* `A` meets `m`'s image (or is it): `A` is then the image of a face `x`
  adjacent to `m` (the kernel face `m` maps its neighbours onto the
  neighbours of its image), and `a`, `x` and `b`, `x` are at distance at most
  three, so `a`, `x`, `b` are one face;
* `k`'s and `n`'s images meet (or coincide): likewise `k` and `n` are
  adjacent (or the same face) in the configuration, so `a` and `b` are at
  distance at most three.

`Near4` adds this case to `Near`; `LiftLinkA4` and `NoLongLiftA4` are
`LiftLinkA` and `NoLongLiftA` with `Near4`.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm

section Local

variable {D : Type*} [Finite D] {G : Hypermap D}

/-- Two faces both adjacent to two further faces that are neither the same nor
adjacent are adjacent to each other (a ring of four faces has a chord).
A copy of the port's private `cross_adj`. -/
theorem cross_adj' (hmin : G.MinimalCounterExample)
    (hB : G.BirkhoffRings) {x y : D} (hxy01 : ¬ G.Adj01 x y) {z t : D}
    (hzt : ¬ G.CFace z t) (hxz : G.Adj x z) (hxt : G.Adj x t) (hyz : G.Adj y z)
    (hyt : G.Adj y t) : G.Adj z t := by
  have hplain := hmin.plain
  obtain ⟨u, hyu, hut⟩ := hyt
  have hxeu : G.Adj x (G.edge u) := (adj_congr_right hut x).mpr hxt
  have hzeeu : G.Adj z (G.edge (G.edge u)) := by
    rw [hplain.edge_edge]
    exact hplain.adj_symm ((adj_congr_left hyu z).mp hyz)
  rcases adj12_edge hmin.planar hplain hmin.bridgeless hmin.cubic hB hxeu hxz hzeeu with h | h
  · rcases h with h | h
    · exact absurd (h.trans hut) hzt
    · exact (adj_congr_right hut z).mp h
  · rw [hplain.edge_edge] at h
    rcases h with h | h
    · exact absurd (Or.inl (h.trans hyu.symm) : G.Adj01 x y) hxy01
    · exact absurd (Or.inr ((adj_congr_right hyu x).mpr h) : G.Adj01 x y) hxy01

end Local

section Defs

variable {D : Type*} (G : Hypermap D)

/-- `a` and `b` are at inner distance at most four. -/
def Near4 (r : List D) (a b : D) : Prop :=
  G.Near r a b ∨ ∃ k m n, G.Kernel r k ∧ G.Kernel r m ∧ G.Kernel r n ∧
    G.Adj k a ∧ G.Adj k m ∧ G.Adj m n ∧ G.Adj n b

/-- `a` and `b` are on the same face, or on two ring faces that are not near. -/
def LiftLinkA4 (r : List D) (a b : D) : Prop :=
  G.CFace a b ∨ (G.Fband r a ∧ G.Fband r b ∧ ¬ G.Near4 r a b)

/-- `NoLongLift` with the links of `LiftLinkA4`. -/
def NoLongLiftA4 (r cc : List D) : Prop :=
  ∀ y₁ y₂ y₃ y₄ : D, y₁ ∈ G.insertE cc → y₂ ∈ G.insertE cc → y₃ ∈ G.insertE cc →
    y₄ ∈ G.insertE cc → y₂ ≠ G.edge y₁ → y₃ ≠ G.edge y₂ → y₄ ≠ G.edge y₃ →
    G.LiftLinkA4 r (G.edge y₁) y₂ → G.LiftLinkA4 r (G.edge y₂) y₃ →
    G.LiftLinkA4 r (G.edge y₃) y₄ → G.Simple [y₁, y₂, y₃, y₄, G.edge y₄] → False

variable {G}

/-- Distance three from two adjacent kernel faces. -/
theorem near_of_adj {r : List D} {k m a b : D} (hk : G.Kernel r k) (hm : G.Kernel r m)
    (hkm : G.Adj k m) (ha : G.Adj k a) (hb : G.Adj m b) : G.Near r a b := by
  obtain ⟨z, hkz, hzm⟩ := hkm
  exact Or.inr ⟨z, (Kernel.congr hkz).mp hk, (Kernel.congr hzm).mpr hm,
    (adj_congr_left hkz a).mp ha, (adj_congr_left hzm.symm b).mp hb⟩

end Defs

/-! ### Through the embedding -/

section Transfer

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}
variable (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
  (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
include hemb hmin hpre

/-- A face adjacent to the image of a kernel face is the image of a face
adjacent to it. -/
theorem adj_lift_kernel {u : Dc} {w : Dm} (hk : Gc.Kernel rc u)
    (hw : Gm.Adj (embed Gc Gm rc h u) w) :
    ∃ x, Gc.Adj u x ∧ Gm.CFace (embed Gc Gm rc h x) w := by
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  obtain ⟨z', hz', hz'w⟩ := hw
  rw [embed_of_kernel hk] at hz'
  obtain ⟨y, huy, rfl⟩ := exists_cface_h hpre hk hz'
  have hky : Gc.Kernel rc y := (Kernel.congr huy).mp hk
  refine ⟨Gc.edge y, ⟨y, huy, Equiv.Perm.SameCycle.refl _ _⟩, ?_⟩
  rw [embedE hemb hplainm hcubm hpre, embed_of_kernel hky]
  exact hz'w

/-- **Lemma A, distance four.** -/
theorem cface_of_near4 {k m n a b : Dc} (hk : Gc.Kernel rc k) (hm : Gc.Kernel rc m)
    (hn : Gc.Kernel rc n) (hka : Gc.Adj k a) (hkm : Gc.Adj k m) (hmn : Gc.Adj m n)
    (hnb : Gc.Adj n b)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b)) : Gc.CFace a b := by
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hinj : Function.Injective (embdd Gc Gm rc h) :=
    embdd_inj hemb hmin.planar hplainm hmin.bridgeless hmin.connected hcubm hmin.birkhoffRings
      hmin.pentagonal hpre
  set e := embed Gc Gm rc h with he
  have hadj : ∀ {p q : Dc}, Gc.Adj p q → Gm.Adj (e p) (e q) :=
    fun hpq => adj_embed hemb hplainm hcubm hpre hinj hpq
  have hcf : ∀ {p q : Dc}, Gc.Near rc p q → Gm.CFace (e p) (e q) → Gc.CFace p q :=
    fun hpq hc => cface_of_near hemb hmin hpre hpq hc
  have hmk : Gc.Adj m k := hplainc.adj_symm hkm
  have hnm : Gc.Adj n m := hplainc.adj_symm hmn
  -- the ring `A, K, M, N` of images
  have hAK : Gm.Adj (e a) (e k) := hplainm.adj_symm (hadj hka)
  have hAN : Gm.Adj (e a) (e n) :=
    (adj_congr_left hab.symm _).mp (hplainm.adj_symm (hadj hnb))
  have hMK : Gm.Adj (e m) (e k) := hadj hmk
  have hMN : Gm.Adj (e m) (e n) := hadj hmn
  by_cases h01 : Gm.Adj01 (e a) (e m)
  · rcases h01 with hAM | hAM
    · -- `A` is `m`'s image: distance two on both sides
      have ham : Gc.CFace a m := cface_of_near2 hemb hmin hpre hk hka hkm hAM
      have hbm : Gc.CFace b m := cface_of_near2 hemb hmin hpre hn hnb hnm (hab.symm.trans hAM)
      exact ham.trans hbm.symm
    · -- `A` meets `m`'s image: it is the image of a neighbour `x` of `m`
      obtain ⟨x, hmx, hxA⟩ := adj_lift_kernel hemb hmin hpre hm (hplainm.adj_symm hAM)
      have hax : Gc.CFace a x := hcf (near_of_adj hk hm hkm hka hmx) hxA.symm
      have hbx : Gc.CFace b x :=
        hcf (near_of_adj hn hm hnm hnb hmx) (hab.symm.trans hxA.symm)
      exact hax.trans hbx.symm
  · by_cases hKN : Gm.CFace (e k) (e n)
    · -- `k` and `n` have one image, so they are one face
      have hkn : Gc.CFace k n := cface_of_near2 hemb hmin hpre hm hmk hmn hKN
      exact cface_of_near2 hemb hmin hpre hk hka ((adj_congr_left hkn.symm b).mp hnb) hab
    · -- the chord joins the images of `k` and `n`, so `k` and `n` are adjacent
      have hKN' : Gm.Adj (e k) (e n) :=
        cross_adj' hmin hmin.birkhoffRings h01 hKN hAK hAN hMK hMN
      obtain ⟨x, hkx, hxN⟩ := adj_lift_kernel hemb hmin hpre hk hKN'
      have hxn : Gc.CFace x n := hcf (near_of_adj hk hm hkm hkx hmn) hxN
      have hkn : Gc.Adj k n := (adj_congr_right hxn k).mp hkx
      exact hcf (near_of_adj hk hn hkn hka hnb) hab

/-- **Lemma A to distance four**: near faces with a common image are one face. -/
theorem cface_of_near4' {a b : Dc} (hn : Gc.Near4 rc a b)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b)) : Gc.CFace a b := by
  rcases hn with hn | ⟨k, m, n, hk, hm, hn, hka, hkm, hmn, hnb⟩
  · exact cface_of_near hemb hmin hpre hn hab
  · exact cface_of_near4 hemb hmin hpre hk hm hn hka hkm hmn hnb hab

/-- Lifting a link through the embedding, with faces near to distance four
kept apart. -/
theorem liftLinkA4_of_embed {a b : Dc} (ha : a ∉ rc) (hb : b ∉ rc)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b)) : Gc.LiftLinkA4 rc a b := by
  rcases liftLinkA_of_embed hemb hmin hpre ha hb hab with h' | ⟨hra, hrb, -⟩
  · exact Or.inl h'
  · by_cases hc : Gc.CFace a b
    · exact Or.inl hc
    · exact Or.inr ⟨hra, hrb, fun hn => hc (cface_of_near4' hemb hmin hpre hn hab)⟩

end Transfer

end Hypermap
end FourColor

import Lean632.NearFour
import Lean632.FiveRing

/-!
# Ring faces that stay apart (Lemma A, inner distance five)

`NearFour` keeps two faces of a configuration apart in a minimal counter-example when they
are at inner distance at most four.  Here the same holds at inner distance five: faces `a`,
`b` with kernel faces `k`, `m`, `n`, `p` such that `a ~ k ~ m ~ n ~ p ~ b`, **provided no face
of the configuration is adjacent to all of `k`, `m`, `n`, `p`**.

If `a` and `b` had one image `A`, then `A, k, m, n, p` (images) would be a cycle of five faces
in the minimal counter-example.  Either two of them coincide or are joined by a chord (then
`a`, `b` are at inner distance at most four and `NearFour` applies), or the cycle is a
chordless ring of five faces.  Such a ring is the ring of neighbours of one face `y₀`
(`five_ring_center`, applied to the contract made of four of its five edges); `y₀` is then
the image of a face of the configuration adjacent to `k`, `m`, `n` and `p`.
-/

namespace FourColor
namespace Hypermap

open Equiv Equiv.Perm

section Local

variable {D : Type*} [Finite D] {G : Hypermap D}

omit [Finite D] in
/-- Adjacent faces are distinct in a bridgeless map. -/
theorem not_cface_of_adj (hbridge : G.Bridgeless) {x y : D} (h : G.Adj x y) : ¬ G.CFace x y := by
  intro hc
  obtain ⟨w, hxw, hwy⟩ := h
  exact hbridge w (hxw.symm.trans (hc.trans (show G.CFace (G.edge w) y from hwy).symm))

theorem fin5_clash : ∀ i i' j' : Fin 5, (i' = i + 1 ∨ i = i' + 1) → (j' = i' + 1 ∨ i' = j' + 1) →
    (j' = i + 1 ∨ i = j' + 1) → False := by decide

/-- Two darts of one node whose edges run along a chordless ring of five faces. -/
theorem node_clash5 (hplain : G.Plain) (hcubic : G.Cubic) {z : Fin 5 → D}
    (hs : ∀ i j, G.CFace (z i) (z j) → i = j)
    (hc : ∀ i j, G.Adj (z i) (z j) → j = i + 1 ∨ i = j + 1)
    {u v : D} {i i' j j' : Fin 5} (hu : G.CFace u (z i)) (hu' : G.CFace (G.edge u) (z i'))
    (hv : G.CFace v (z j)) (hv' : G.CFace (G.edge v) (z j'))
    (hi : i' = i + 1 ∨ i = i' + 1) (hj : j' = j + 1 ∨ j = j' + 1)
    (hne : (i, i') ≠ (j, j')) (hn : G.CNode u v) : False := by
  -- the case `v = node (node u)`
  have key : ∀ {u v : D} {i i' j j' : Fin 5}, G.CFace u (z i) → G.CFace (G.edge u) (z i') →
      G.CFace v (z j) → G.CFace (G.edge v) (z j') → (i' = i + 1 ∨ i = i' + 1) →
      (j' = j + 1 ∨ j = j' + 1) → v = G.node (G.node u) → False := by
    intro u v i i' j j' hu hu' hv hv' hi hj hvu
    have h1 : G.node (G.node u) = G.face (G.edge u) := by
      rw [← nodeInv_eq, hcubic.nodeInv_eq]
    have hvf : G.CFace (G.edge u) v := by rw [hvu, h1]; exact G.cface_face _
    have hji : j = i' := hs _ _ (hv.symm.trans (hvf.symm.trans hu'))
    have hnv : G.node v = u := by rw [hvu]; exact hcubic.node_node_node u
    have h2 : G.node u = G.face (G.edge v) := by
      have := nodeInv_eq G v
      rw [hcubic.nodeInv_eq, hnv] at this
      exact this
    have hadj : G.Adj (z i) (z j') := by
      have h3 : G.Adj u (G.node u) := adj_node_self hplain u
      have h4 : G.CFace (G.node u) (z j') := by
        rw [h2]; exact (G.cface_face _).symm.trans hv'
      exact (adj_congr_left hu _).mp ((adj_congr_right h4 u).mp h3)
    have h5 := hc _ _ hadj
    rw [hji] at hj
    exact fin5_clash i i' j' hi hj h5
  by_cases huv : u = v
  · subst huv
    have h1 : i = j := hs _ _ (hu.symm.trans hv)
    have h2 : i' = j' := hs _ _ (hu'.symm.trans hv')
    exact hne (by rw [h1, h2])
  · rcases hcubic.cnode_iff.mp hn with h | h | h
    · exact huv h.symm
    · -- `v = node u`, so `u = node (node v)`
      have : u = G.node (G.node v) := by
        rw [h]; exact (hcubic.node_node_node u).symm
      exact key hv hv' hu hu' hj hi this
    · exact key hu hu' hv hv' hi hj h

/-- **A chordless ring of five faces surrounds one face.** -/
theorem five_faces_center (hmin : G.MinimalCounterExample) {z : Fin 5 → D}
    (hl : ∀ i, G.CFace (G.edge (z i)) (z (i + 1)))
    (hs : ∀ i j, G.CFace (z i) (z j) → i = j)
    (hc : ∀ i j, G.Adj (z i) (z j) → j = i + 1 ∨ i = j + 1) :
    ∃ y0 : D, ∀ i, G.Adj y0 (z i) := by
  classical
  have hplain := hmin.plain
  have hcubic := hmin.cubic
  -- the contract: four of the five edges
  let L : List (D × Fin 5 × Fin 5) :=
    [(z 1, 1, 2), (G.edge (z 1), 2, 1), (z 2, 2, 3), (G.edge (z 2), 3, 2),
     (z 3, 3, 4), (G.edge (z 3), 4, 3), (z 4, 4, 0), (G.edge (z 4), 0, 4)]
  have hL : ∀ t ∈ L, G.CFace t.1 (z t.2.1) ∧ G.CFace (G.edge t.1) (z t.2.2) ∧
      (t.2.2 = t.2.1 + 1 ∨ t.2.1 = t.2.2 + 1) := by
    intro t ht
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨SameCycle.refl _ _, hl 1, Or.inl rfl⟩
    · exact ⟨hl 1, by rw [hplain.edge_edge], Or.inr rfl⟩
    · exact ⟨SameCycle.refl _ _, hl 2, Or.inl rfl⟩
    · exact ⟨hl 2, by rw [hplain.edge_edge], Or.inr rfl⟩
    · exact ⟨SameCycle.refl _ _, hl 3, Or.inl rfl⟩
    · exact ⟨hl 3, by rw [hplain.edge_edge], Or.inr rfl⟩
    · exact ⟨SameCycle.refl _ _, hl 4, Or.inl rfl⟩
    · exact ⟨hl 4, by rw [hplain.edge_edge], Or.inr rfl⟩
  have hnd : (L.map Prod.snd).Nodup := by
    show ([(1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 0), (0, 4)] :
      List (Fin 5 × Fin 5)).Nodup
    decide
  have hsp : G.Sparse (G.insertE [z 1, z 2, z 3, z 4]) := by
    have hins : G.insertE [z 1, z 2, z 3, z 4] = L.map Prod.fst := rfl
    rw [hins]
    unfold Sparse
    rw [List.pairwise_map]
    have hnd' : L.Pairwise (fun s t => s.2 ≠ t.2) := List.pairwise_map.mp hnd
    refine hnd'.imp_of_mem ?_
    intro s t hs' ht' hne hn
    obtain ⟨a1, a2, a3⟩ := hL s hs'
    obtain ⟨b1, b2, b3⟩ := hL t ht'
    exact node_clash5 hplain hcubic hs hc a1 a2 b1 b2 a3 b3 hne hn
  have hcr : G.ContractRing [z 1, z 2, z 3, z 4] [z 0, z 1, z 2, z 3, z 4] := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, trivial, ?_⟩
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      exact ⟨hl 0, hl 1, hl 2, hl 3⟩
    · intro x hx y hy
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq, List.head?_cons] at hx hy
      subst hx; subst hy
      exact hl 4
    · have hp : [z 0, z 1, z 2, z 3, z 4] = (List.finRange 5).map z := by
        simp [List.finRange_succ]
      rw [hp]
      unfold Simple
      rw [List.pairwise_map]
      exact (List.nodup_finRange 5).imp (fun hne h => hne (hs _ _ h))
    · intro x hx
      simp only [List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [insertE, List.mem_cons, List.not_mem_nil, or_false]
      rcases hx with rfl | rfl | rfl | rfl <;> simp
  obtain ⟨y0, -, hy0⟩ := five_ring_center hmin hmin.birkhoffRings hsp hcr rfl
  refine ⟨y0, fun i => hy0 (z i) ⟨z i, ?_, SameCycle.refl _ _⟩⟩
  fin_cases i <;> simp

end Local

section Defs

variable {D : Type*} (G : Hypermap D)

/-- `a` and `b` are at inner distance at most five, with no apex over the four kernel faces
of a path of length five. -/
def Near5 (r : List D) (a b : D) : Prop :=
  G.Near4 r a b ∨ ∃ k m n p, G.Kernel r k ∧ G.Kernel r m ∧ G.Kernel r n ∧ G.Kernel r p ∧
    G.Adj k a ∧ G.Adj k m ∧ G.Adj m n ∧ G.Adj n p ∧ G.Adj p b ∧
    ∀ x, G.Adj k x → G.Adj m x → G.Adj n x → G.Adj p x → False

/-- `a` and `b` are on the same face, or on two ring faces that are not near. -/
def LiftLinkA5 (r : List D) (a b : D) : Prop :=
  G.CFace a b ∨ (G.Fband r a ∧ G.Fband r b ∧ ¬ G.Near5 r a b)

end Defs

section Transfer

variable {Dc Dm : Type*} [Finite Dc] [Finite Dm] {Gc : Hypermap Dc} {Gm : Hypermap Dm}
variable {rc : List Dc} {h : Dc → Dm}
variable (hemb : Gc.Embeddable rc) (hmin : Gm.MinimalCounterExample)
  (hpre : Preembedding Gc Gm h {z | Gc.Kernel rc z})
include hemb hmin hpre

/-- **Lemma A, distance five.** -/
theorem cface_of_near5 {k m n p a b : Dc} (hk : Gc.Kernel rc k) (hm : Gc.Kernel rc m)
    (hn : Gc.Kernel rc n) (hp : Gc.Kernel rc p) (hka : Gc.Adj k a) (hkm : Gc.Adj k m)
    (hmn : Gc.Adj m n) (hnp : Gc.Adj n p) (hpb : Gc.Adj p b)
    (hno : ∀ x, Gc.Adj k x → Gc.Adj m x → Gc.Adj n x → Gc.Adj p x → False)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b)) : Gc.CFace a b := by
  classical
  have hplainc : Gc.Plain := hemb.base.base.base.base.plain
  have hplainm : Gm.Plain := hmin.plain
  have hcubm : Gm.Cubic := hmin.plainCubicPentagonal.base.cubic
  have hbr := hmin.bridgeless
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
  have hpn : Gc.Adj p n := hplainc.adj_symm hnp
  -- the cycle `A, K, M, N, P` of images
  have hKA : Gm.Adj (e k) (e a) := hadj hka
  have hAK : Gm.Adj (e a) (e k) := hplainm.adj_symm hKA
  have hKM : Gm.Adj (e k) (e m) := hadj hkm
  have hMN : Gm.Adj (e m) (e n) := hadj hmn
  have hNP : Gm.Adj (e n) (e p) := hadj hnp
  have hPA : Gm.Adj (e p) (e a) := (adj_congr_right hab.symm _).mp (hadj hpb)
  by_cases c02 : Gm.Adj01 (e a) (e m)
  · rcases c02 with hAM | hAM
    · have ham : Gc.CFace a m := cface_of_near2 hemb hmin hpre hk hka hkm hAM
      have hbm : Gc.CFace b m := hcf (near_of_adj hp hn hpn hpb hnm) (hab.symm.trans hAM)
      exact ham.trans hbm.symm
    · obtain ⟨x, hmx, hxA⟩ := adj_lift_kernel hemb hmin hpre hm (hplainm.adj_symm hAM)
      have hax : Gc.CFace a x := hcf (near_of_adj hk hm hkm hka hmx) hxA.symm
      have hbx : Gc.CFace b x :=
        cface_of_near4 hemb hmin hpre hp hn hm hpb hpn hnm hmx (hab.symm.trans hxA.symm)
      exact hax.trans hbx.symm
  by_cases c03 : Gm.Adj01 (e a) (e n)
  · rcases c03 with hAN | hAN
    · have han : Gc.CFace a n := hcf (near_of_adj hk hm hkm hka hmn) hAN
      have hbn : Gc.CFace b n := cface_of_near2 hemb hmin hpre hp hpb hpn (hab.symm.trans hAN)
      exact han.trans hbn.symm
    · obtain ⟨x, hnx, hxA⟩ := adj_lift_kernel hemb hmin hpre hn (hplainm.adj_symm hAN)
      have hax : Gc.CFace a x :=
        cface_of_near4 hemb hmin hpre hk hm hn hka hkm hmn hnx hxA.symm
      have hbx : Gc.CFace b x := hcf (near_of_adj hp hn hpn hpb hnx) (hab.symm.trans hxA.symm)
      exact hax.trans hbx.symm
  by_cases c13 : Gm.Adj01 (e k) (e n)
  · rcases c13 with hKN | hKN
    · have hkn : Gc.CFace k n := cface_of_near2 hemb hmin hpre hm hmk hmn hKN
      have hna : Gc.Adj n a := (adj_congr_left hkn a).mp hka
      exact hcf (near_of_adj hn hp hnp hna hpb) hab
    · obtain ⟨x, hkx, hxN⟩ := adj_lift_kernel hemb hmin hpre hk hKN
      have hxn : Gc.CFace x n := hcf (near_of_adj hk hm hkm hkx hmn) hxN
      have hkn : Gc.Adj k n := (adj_congr_right hxn k).mp hkx
      exact cface_of_near4 hemb hmin hpre hk hn hp hka hkn hnp hpb hab
  by_cases c14 : Gm.Adj01 (e k) (e p)
  · rcases c14 with hKP | hKP
    · have hkp : Gc.CFace k p := hcf (near_of_adj hm hn hmn hmk hnp) hKP
      have hkb : Gc.Adj k b := (adj_congr_left hkp b).mpr hpb
      exact cface_of_near2 hemb hmin hpre hk hka hkb hab
    · obtain ⟨x, hkx, hxP⟩ := adj_lift_kernel hemb hmin hpre hk hKP
      have hxp : Gc.CFace x p :=
        cface_of_near4 hemb hmin hpre hk hm hn hkx hkm hmn hnp hxP
      have hkp : Gc.Adj k p := (adj_congr_right hxp k).mp hkx
      exact hcf (near_of_adj hk hp hkp hka hpb) hab
  by_cases c24 : Gm.Adj01 (e m) (e p)
  · rcases c24 with hMP | hMP
    · have hmp : Gc.CFace m p := cface_of_near2 hemb hmin hpre hn hnm hnp hMP
      have hmb : Gc.Adj m b := (adj_congr_left hmp b).mpr hpb
      exact hcf (near_of_adj hk hm hkm hka hmb) hab
    · obtain ⟨x, hmx, hxP⟩ := adj_lift_kernel hemb hmin hpre hm hMP
      have hxp : Gc.CFace x p := hcf (near_of_adj hm hn hmn hmx hnp) hxP
      have hmp : Gc.Adj m p := (adj_congr_right hxp m).mp hmx
      exact cface_of_near4 hemb hmin hpre hk hm hp hka hkm hmp hpb hab
  -- the chordless ring
  exfalso
  let f : Fin 5 → Dm := ![e a, e k, e m, e n, e p]
  -- faces pairwise distinct
  have sym01 : ∀ {x y : Dm}, ¬ Gm.Adj01 x y → ¬ Gm.Adj01 y x := by
    intro x y hxy hyx
    rcases hyx with h' | h'
    · exact hxy (Or.inl h'.symm)
    · exact hxy (Or.inr (hplainm.adj_symm h'))
  have hA01 : ∀ i j : Fin 5, Gm.Adj01 (f i) (f j) → i = j ∨ j = i + 1 ∨ i = j + 1 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact absurd hij c02
      | exact absurd hij c03
      | exact absurd hij c13
      | exact absurd hij c14
      | exact absurd hij c24
      | exact absurd hij (sym01 c02)
      | exact absurd hij (sym01 c03)
      | exact absurd hij (sym01 c13)
      | exact absurd hij (sym01 c14)
      | exact absurd hij (sym01 c24)
  have hAdjF : ∀ i : Fin 5, Gm.Adj (f i) (f (i + 1)) := by
    intro i
    fin_cases i
    · exact hAK
    · exact hKM
    · exact hMN
    · exact hNP
    · exact hPA
  have hSF : ∀ i j : Fin 5, Gm.CFace (f i) (f j) → i = j := by
    intro i j hij
    rcases hA01 i j (Or.inl hij) with h' | h' | h'
    · exact h'
    · subst h'; exact absurd hij (not_cface_of_adj hbr (hAdjF i))
    · subst h'; exact absurd hij.symm (not_cface_of_adj hbr (hAdjF j))
  have hCF : ∀ i j : Fin 5, Gm.Adj (f i) (f j) → j = i + 1 ∨ i = j + 1 := by
    intro i j hij
    rcases hA01 i j (Or.inr hij) with h' | h'
    · subst h'; exact absurd (SameCycle.refl _ _) (not_cface_of_adj hbr hij)
    · exact h'
  -- ring darts
  have hex : ∀ i : Fin 5, ∃ w, Gm.CFace (f i) w ∧ Gm.CFace (Gm.edge w) (f (i + 1)) :=
    fun i => hAdjF i
  choose z hz1 hz2 using hex
  have hl : ∀ i, Gm.CFace (Gm.edge (z i)) (z (i + 1)) := fun i => (hz2 i).trans (hz1 (i + 1))
  have hs : ∀ i j, Gm.CFace (z i) (z j) → i = j :=
    fun i j hij => hSF i j ((hz1 i).trans (hij.trans (hz1 j).symm))
  have hc : ∀ i j, Gm.Adj (z i) (z j) → j = i + 1 ∨ i = j + 1 :=
    fun i j hij => hCF i j ((adj_congr_left (hz1 i) _).mpr ((adj_congr_right (hz1 j) _).mpr hij))
  obtain ⟨y0, hy0⟩ := five_faces_center hmin hl hs hc
  have hyf : ∀ i, Gm.Adj (f i) y0 := fun i =>
    hplainm.adj_symm ((adj_congr_right (hz1 i) _).mpr (hy0 i))
  obtain ⟨xk, hkxk, hxk⟩ := adj_lift_kernel hemb hmin hpre hk (hyf 1)
  obtain ⟨xm, hmxm, hxm⟩ := adj_lift_kernel hemb hmin hpre hm (hyf 2)
  obtain ⟨xn, hnxn, hxn⟩ := adj_lift_kernel hemb hmin hpre hn (hyf 3)
  obtain ⟨xp, hpxp, hxp⟩ := adj_lift_kernel hemb hmin hpre hp (hyf 4)
  have e1 : Gc.CFace xk xm := hcf (near_of_adj hk hm hkm hkxk hmxm) (hxk.trans hxm.symm)
  have e2 : Gc.CFace xm xn := hcf (near_of_adj hm hn hmn hmxm hnxn) (hxm.trans hxn.symm)
  have e3 : Gc.CFace xn xp := hcf (near_of_adj hn hp hnp hnxn hpxp) (hxn.trans hxp.symm)
  exact hno xk hkxk ((adj_congr_right e1 m).mpr hmxm)
    ((adj_congr_right (e1.trans e2) n).mpr hnxn)
    ((adj_congr_right (e1.trans (e2.trans e3)) p).mpr hpxp)

/-- **Lemma A to distance five**: near faces with a common image are one face. -/
theorem cface_of_near5' {a b : Dc} (hn : Gc.Near5 rc a b)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b)) : Gc.CFace a b := by
  rcases hn with hn | ⟨k, m, n, p, hk, hm, hn, hp, hka, hkm, hmn, hnp, hpb, hno⟩
  · exact cface_of_near4' hemb hmin hpre hn hab
  · exact cface_of_near5 hemb hmin hpre hk hm hn hp hka hkm hmn hnp hpb hno hab

/-- Lifting a link through the embedding, with faces near to distance five kept apart. -/
theorem liftLinkA5_of_embed {a b : Dc} (ha : a ∉ rc) (hb : b ∉ rc)
    (hab : Gm.CFace (embed Gc Gm rc h a) (embed Gc Gm rc h b)) : Gc.LiftLinkA5 rc a b := by
  rcases liftLinkA_of_embed hemb hmin hpre ha hb hab with h' | ⟨hra, hrb, -⟩
  · exact Or.inl h'
  · by_cases hc : Gc.CFace a b
    · exact Or.inl hc
    · exact Or.inr ⟨hra, hrb, fun hn => hc (cface_of_near5' hemb hmin hpre hn hab)⟩

end Transfer

end Hypermap
end FourColor

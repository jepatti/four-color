module

public import FCT.Pentagon
public import FCT.Meet5Sound
public import FCT.Faces2

@[expose] public section

/-!
# Birkhoff's five-cut: the two fillings

`tree_fill`: two node splits at a node give a coloring where dart `a` differs from the darts
two and three steps on (the "tree" filling of a five-ring).
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function

universe u

variable {D : Type u} [DecidableEq D] [Finite D]

/-- **Tree filling.** -/
theorem tree_fill (M : Map D) (hP : M.Planar) (hp : M.Plain) (hb : M.Bridgeless) (a : D)
    (h2 : a ≠ M.n (M.n a)) (h3 : a ≠ M.n (M.n (M.n a)))
    (hf2 : ¬ M.f.SameCycle a (M.n (M.n a))) (hf3 : ¬ M.f.SameCycle a (M.n (M.n (M.n a))))
    (hcol : ∀ (E : Type u) [DecidableEq E] [Finite E] (N : Map E), N.Planar → N.Plain →
      N.Bridgeless → orbits N.f = orbits M.f → N.FourColorable) :
    ∃ κ, M.Coloring κ ∧ κ a ≠ κ (M.n (M.n a)) ∧ κ a ≠ κ (M.n (M.n (M.n a))) := by
  classical
  have hn2 : M.n.SameCycle a (M.n (M.n a)) := sc_of_iter 2 rfl
  set S1 := splitNode M a (M.n (M.n a)) with hS1
  have hab : (.inl a : D ⊕ Bool) ≠ .inl (M.n (M.n (M.n a))) := by simpa using h3
  have hn3 : S1.n.SameCycle (.inl a) (.inl (M.n (M.n (M.n a)))) := sc_of_iter 2 (by
    simp [hS1, split_n_inl h2, split_n_p h2])
  have hf3' : ¬ S1.f.SameCycle (.inl a) (.inl (M.n (M.n (M.n a)))) := fun h =>
    hf3 (((split_detour h2).sameCycle_iff _ _).1 h)
  set S2 := splitNode S1 (.inl a) (.inl (M.n (M.n (M.n a)))) with hS2
  have P2 : S2.Planar := split_planar hab hn3 hf3' (split_planar h2 hn2 hf2 hP)
  have p2 : S2.Plain := split_plain (split_plain hp)
  have b2 : S2.Bridgeless := split_bridgeless hab (split_bridgeless h2 hb hf2) hf3'
  have F2 : orbits S2.f = orbits M.f := by rw [hS2, split_faces hab, hS1, split_faces h2]
  obtain ⟨κ2, hκ2⟩ := hcol _ S2 P2 p2 b2 F2
  obtain ⟨hκ1, d3⟩ := split_coloring hab hκ2
  obtain ⟨hκ0, d2⟩ := split_coloring h2 hκ1
  exact ⟨_, hκ0, d2, d3⟩


section Hub5

variable {G : Map D} (hp : G.Plain) {K : D → Prop} (hK : G.NClosed K) (r0 : {z // G.Outer K z})
  (h0 : G.CutK K r0.1) {k : ℕ} (hk : 0 < k)
  (hper : minimalPeriod (G.shrink (G.Outer K)).n r0 = k)
  (hcut : ∀ s, G.CutK K s → ∃ i < k, s = ((G.shrink (G.Outer K)).rd r0 i).1)
  (hface : ∀ i m, i < k → m < k →
    G.f.SameCycle ((G.shrink (G.Outer K)).rd r0 i).1 ((G.shrink (G.Outer K)).rd r0 m).1 → i = m)

open FCT.Bulk in
include hp hK h0 hk hper hcut hface in
/-- **Birkhoff, cuts of size 5.** As `cut_eq4`, for a cut of size 5 with two whole faces on each
side: trees and the pentagon fill each side, and `meet5` makes the trace sets meet. -/
theorem cut_eq5 (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow) (hk5 : k = 5)
    (hin : ∃ z₁ z₂, ¬ G.f.SameCycle z₁ z₂ ∧ (∀ i, G.Inner K ((⇑G.f)^[i] z₁)) ∧
      ∀ i, G.Inner K ((⇑G.f)^[i] z₂))
    (hout : ∃ z₁ z₂, ¬ G.f.SameCycle z₁ z₂ ∧ (∀ i, G.Inner (Kc K) ((⇑G.f)^[i] z₁)) ∧
      ∀ i, G.Inner (Kc K) ((⇑G.f)^[i] z₂)) :
    G.FourColorable := by
  classical
  subst hk5
  obtain ⟨hK1, hP1, hR1, hK2, hP2, hR2⟩ := cut_sets hp hK r0 h0 hk hper hcut hface hP
  obtain ⟨zi₁, zi₂, hzi, hzi₁, hzi₂⟩ := hin
  obtain ⟨zo₁, zo₂, hzo, hzo₁, hzo₂⟩ := hout
  set O := G.shrink (G.Outer K)
  set I := G.shrink (G.Outer (Kc K))
  have hOP := G.planar_shrink hp (G.outer_eclosed hp K) hP
  have hOp := G.plain_shrink hp (G.outer_eclosed hp K)
  have hOb := G.bridgeless_shrink hp (G.outer_eclosed hp K) hb
  have hOf : orbits O.f + 1 < orbits G.f :=
    G.faces_shrink_lt2 _ (fun i h => h (hzi₁ i)) (fun i h => h (hzi₂ i)) hzi
  have hIP := G.planar_shrink hp (G.outer_eclosed hp (Kc K)) hP
  have hIp := G.plain_shrink hp (G.outer_eclosed hp (Kc K))
  have hIb := G.bridgeless_shrink hp (G.outer_eclosed hp (Kc K)) hb
  have hIf : orbits I.f + 1 < orbits G.f :=
    G.faces_shrink_lt2 _ (fun i h => h (hzo₁ i)) (fun i h => h (hzo₂ i)) hzo
  have cO1 : ∀ (E : Type u) [DecidableEq E] [Finite E] (N : Map E), N.Planar → N.Plain →
      N.Bridgeless → orbits N.f = orbits O.f → N.FourColorable :=
    fun E _ _ N a b c h => hmin E N a b c (by omega)
  have cO2 : ∀ (E : Type u) [DecidableEq E] [Finite E] (N : Map E), N.Planar → N.Plain →
      N.Bridgeless → orbits N.f = orbits O.f + 1 → N.FourColorable :=
    fun E _ _ N a b c h => hmin E N a b c (by omega)
  have cI1 : ∀ (E : Type u) [DecidableEq E] [Finite E] (N : Map E), N.Planar → N.Plain →
      N.Bridgeless → orbits N.f = orbits I.f → N.FourColorable :=
    fun E _ _ N a b c h => hmin E N a b c (by omega)
  have cI2 : ∀ (E : Type u) [DecidableEq E] [Finite E] (N : Map E), N.Planar → N.Plain →
      N.Bridgeless → orbits N.f = orbits I.f + 1 → N.FourColorable :=
    fun E _ _ N a b c h => hmin E N a b c (by omega)
  have rdm := rd_mod' (O := O) (r0 := r0) hper
  have nO : ∀ j, O.n (O.rd r0 j) = O.rd r0 (j + 1) := fun j => (iterate_succ_apply' _ _ _).symm
  have Ord : ∀ a b, a < 5 → b < 5 → a ≠ b → O.rd r0 a ≠ O.rd r0 b :=
    fun a b ha hb hab h => hab (iter_inj _ _ (hper ▸ ha) (hper ▸ hb) h)
  -- O side: trees
  have tO : ∀ s < 5, ∃ v, O.nodeSet r0 5 v ∧ Dred.get v s ≠ Dred.get v ((s + 2) % 5) ∧
      Dred.get v s ≠ Dred.get v ((s + 3) % 5) := by
    intro s hs
    have e2 : O.n (O.n (O.rd r0 s)) = O.rd r0 ((s + 2) % 5) := by rw [nO, nO, rdm (s + 1 + 1)]
    have e3 : O.n (O.n (O.n (O.rd r0 s))) = O.rd r0 ((s + 3) % 5) := by
      rw [nO, nO, nO, rdm (s + 1 + 1 + 1)]
    have m2 : (s + 2) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have m3 : (s + 3) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    obtain ⟨κ, hκ, d2, d3⟩ := tree_fill O hOP hOp hOb (O.rd r0 s)
      (by rw [e2]; exact Ord _ _ hs m2 (by omega)) (by rw [e3]; exact Ord _ _ hs m3 (by omega))
      (by rw [e2]; exact O_face_ne r0 hface hs m2 (by omega))
      (by rw [e3]; exact O_face_ne r0 hface hs m3 (by omega)) cO1
    rw [e2] at d2; rw [e3] at d3
    refine ⟨_, ⟨κ, hκ, rfl⟩, ?_, ?_⟩
    · rw [get_nodeVec κ hs, get_nodeVec κ m2]; exact fun h => d2 (Fin.ext h)
    · rw [get_nodeVec κ hs, get_nodeVec κ m3]; exact fun h => d3 (Fin.ext h)
  -- O side: pentagon
  have pO : ∃ v, O.nodeSet r0 5 v ∧ ∃ c < 4, ∀ i < 5, Dred.get v i ≠ c := by
    obtain ⟨κ, hκ, c, hc⟩ := pent_fill O hOP hOp hOb r0
      (fun i j hi hj h => by
        by_contra hne; exact Ord i j hi hj hne h) (hper ▸ iterate_minimalPeriod) cO2
    refine ⟨_, ⟨κ, hκ, rfl⟩, c.val, c.isLt, fun i hi => ?_⟩
    rw [get_nodeVec κ hi]; exact fun h => hc i hi (Fin.ext h)
  -- I side
  have dIeq : ∀ a b, a % 5 = b % 5 → dI hp hK r0 h0 a = dI hp hK r0 h0 b := by
    intro a b h; rw [dI_mod hp hK r0 h0 hper a, dI_mod hp hK r0 h0 hper b, h]
  have dIne : ∀ a b, a % 5 ≠ b % 5 → dI hp hK r0 h0 a ≠ dI hp hK r0 h0 b := by
    intro a b h e
    rw [dI_mod hp hK r0 h0 hper a, dI_mod hp hK r0 h0 hper b] at e
    exact h (dI_inj hp hK r0 h0 hk hper hcut hface (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) e)
  have nI : ∀ i, I.n (dI hp hK r0 h0 (i + 1)) = dI hp hK r0 h0 i :=
    I_n_dI hp hK r0 h0 hk hper hcut hface
  have tI : ∀ κ, I.Coloring κ → ∀ j, j < 5 →
      Dred.get (I.nodeVec (dI hp hK r0 h0 0) 5 κ).reverse j = (κ (dI hp hK r0 h0 (j + 1))).val := by
    intro κ hκ j hj
    rw [get_reverse (by rw [nodeVec_length]; exact hj), nodeVec_length,
      get_nodeVec κ (by omega), I_rd hp hK r0 h0 hk hper hcut hface, dIeq _ (j + 1) (by omega)]
  have tI' : ∀ s < 5, ∃ v, I.nodeSet (dI hp hK r0 h0 0) 5 v.reverse ∧
      Dred.get v s ≠ Dred.get v ((s + 2) % 5) ∧ Dred.get v s ≠ Dred.get v ((s + 3) % 5) := by
    intro s hs
    set a := dI hp hK r0 h0 (s + 1)
    have e1 : I.n a = dI hp hK r0 h0 (s + 4 + 1) := by rw [nI, dIeq s (s + 4 + 1) (by omega)]
    have e2 : I.n (I.n a) = dI hp hK r0 h0 ((s + 3) % 5 + 1) := by
      rw [e1, nI]; exact dIeq _ _ (by omega)
    have e3 : I.n (I.n (I.n a)) = dI hp hK r0 h0 ((s + 2) % 5 + 1) := by
      rw [e1, nI, dIeq (s + 4) (s + 3 + 1) (by omega), nI]; exact dIeq _ _ (by omega)
    have m2 : (s + 2) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    have m3 : (s + 3) % 5 < 5 := Nat.mod_lt _ (by norm_num)
    obtain ⟨κ, hκ, d2, d3⟩ := tree_fill I hIP hIp hIb a
      (by rw [e2]; exact dIne _ _ (by omega)) (by rw [e3]; exact dIne _ _ (by omega))
      (by rw [e2]; exact I_face_ne hp hK r0 h0 hface hs m3 (by omega))
      (by rw [e3]; exact I_face_ne hp hK r0 h0 hface hs m2 (by omega)) cI1
    rw [e2] at d2; rw [e3] at d3
    refine ⟨(I.nodeVec (dI hp hK r0 h0 0) 5 κ).reverse, ⟨κ, hκ, (List.reverse_reverse _).symm⟩,
      ?_, ?_⟩
    · rw [tI κ hκ s hs, tI κ hκ _ m2]; exact fun h => d3 (Fin.ext h)
    · rw [tI κ hκ s hs, tI κ hκ _ m3]; exact fun h => d2 (Fin.ext h)
  have pI : ∃ v, I.nodeSet (dI hp hK r0 h0 0) 5 v.reverse ∧ ∃ c < 4, ∀ i < 5, Dred.get v i ≠ c := by
    have IR : ∀ i, (⇑I.n)^[i] (dI hp hK r0 h0 0) = dI hp hK r0 h0 (i * (5 - 1)) :=
      I_rd hp hK r0 h0 hk hper hcut hface
    obtain ⟨κ, hκ, c, hc⟩ := pent_fill I hIP hIp hIb (dI hp hK r0 h0 0)
      (fun i j hi hj h => by
        rw [IR, IR] at h; by_contra hne; exact dIne _ _ (by omega) h)
      (by rw [IR]; exact dIeq _ _ (by omega)) cI2
    refine ⟨(I.nodeVec (dI hp hK r0 h0 0) 5 κ).reverse, ⟨κ, hκ, (List.reverse_reverse _).symm⟩,
      c.val, c.isLt, fun j hj => ?_⟩
    rw [tI κ hκ j hj]
    have : dI hp hK r0 h0 (j + 1) = (⇑I.n)^[(5 - (j + 1) % 5) % 5] (dI hp hK r0 h0 0) := by
      rw [IR]; exact dIeq _ _ (by omega)
    rw [this]
    exact fun h => hc _ (Nat.mod_lt _ (by norm_num)) (Fin.ext h)
  apply cut_of_meet hp hK r0 h0 hk hper hcut hface
  exact FCT.M5.meet5 hK1 hP1 hR1 hK2 hP2 hR2 tO pO tI' pI

end Hub5

end FCT.Map

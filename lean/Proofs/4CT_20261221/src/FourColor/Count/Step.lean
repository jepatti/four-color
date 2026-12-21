-- Contains code adapted from Chris Emery's Lean 4 port (corun1024/4ct at 3db71e0),
-- MIT License, Copyright (c) 2026 Chris Emery; full text in upstream/lean-port/LICENSE.
-- Changes: Copyright (c) 2026 Jeff Patti, MIT (see LICENSE).
import FourColor.Count.Contract

/-!
# The Kempe closure theorem, counting form

`Kempe_count`: for a planar plain quasicubic hypermap whose ring is a duplicate-free node cycle,
the number of colorings with a given ring trace is a sum of indicator functions of chromogram
match sets.  The proof replays the port's `kempeWitness_step` / `kempeWitness_of_card_le`
(FourColor/Kempe.lean), with each existence step replaced by an exact count of colorings
across the contraction (`cEquiv`, `coloring_ext_iff`, `pairCount_cons_cons`).
-/

namespace FourColor
namespace Count

open Color Hypermap

universe u

noncomputable section


/-- Words of the merged chromogram in case (b). -/
def bWords : Chromogram → List Chromogram
  | s1 :: s2 :: w => List.replicate (mult s1 s2) (kempeRot s1 s2 w)
  | _ => []

theorem bWords_sum (c : Color) (R : List Color) (w : Chromogram) :
    ((bWords w).map fun x => ind (matchg [] (c :: R) x)).sum = pairCount c R w := by
  match w with
  | s1 :: s2 :: w' => rw [bWords, sum_replicate_map, pairCount_cons_cons]
  | [] => rw [pairCount_short _ _ _ (by simp)]; rfl
  | [_] => rw [pairCount_short _ _ _ (by simp)]; rfl

theorem kempeRot_ne_nil (s1 s2 : GramSymbol) (w : Chromogram) : ∃ s w', kempeRot s1 s2 w = s :: w' := by
  unfold kempeRot; split_ifs <;> exact ⟨_, _, rfl⟩

theorem bWords_nil (w : Chromogram) : ((bWords w).map fun x => ind (matchg [] [] x)).sum = 0 := by
  match w with
  | s1 :: s2 :: w' =>
    obtain ⟨s, w'', h⟩ := kempeRot_ne_nil s1 s2 w'
    rw [bWords, sum_replicate_map, h]; simp [ind, matchg]
  | [] => rfl
  | [_] => rfl

theorem sum_list_finset {α : Type*} [Fintype α] (l : List Chromogram) (f : α → Chromogram → ℕ) :
    (l.map fun w => ∑ a, f a w).sum = ∑ a, (l.map (f a)).sum := by
  induction l with
  | nil => simp
  | cons w l ih => simp [ih, Finset.sum_add_distrib]

theorem sum_list_ite (l : List Chromogram) (C : Prop) [Decidable C] (g : Chromogram → ℕ) :
    (l.map fun w => if C then g w else 0).sum = if C then (l.map g).sum else 0 := by
  split_ifs <;> simp

theorem ite_sum_zero {α : Type*} [Fintype α] (C : Prop) [Decidable C] (f : α → ℕ) :
    (if C then ∑ a, f a else 0) = ∑ a, if C then f a else 0 := by
  split_ifs <;> simp

theorem dup_ind (c c' : Color) (R : List Color) (w : Chromogram) :
    ind (matchg [] (c :: c' :: R) (.skip :: .skip :: w)) + ind (matchg [] (c :: c' :: R) (.push :: .pop0 :: w))
      = (if c = c' ∧ c ≠ 0 then 1 else 0) * ind (matchg [] R w) := by
  cases c <;> cases c' <;> simp [ind, matchg, matchStep] <;> split_ifs <;> simp_all

theorem cntR_short {D : Type*} [Fintype D] [DecidableEq D] (G : Hypermap D) (s : List D) (et : List Color)
    (h : et.length < s.length) : cntR G s et = 0 := by
  unfold cntR
  refine Finset.sum_eq_zero fun k _ => if_neg ?_
  rintro ⟨-, h2⟩
  have := congrArg List.length h2
  simp [rotTrace] at this
  omega

theorem count_step {n : ℕ}
    (ih : ∀ (E : Type u) [Fintype E] [DecidableEq E] (H : Hypermap E) (t : List E),
      Nat.card E ≤ n → H.UcyclePlanarPlainQuasicubic t → Rep (cntT H t))
    {D : Type u} [Fintype D] [DecidableEq D] {G : Hypermap D} {z : D} {q : List D}
    (hcard : Nat.card D ≤ n + 1)
    (geo : G.UcyclePlanarPlainQuasicubic (z :: q))
    (hnid : ∀ x : D, G.node x ≠ x)
    (hfz : G.face z = z ∨ G.face z ∉ (z :: q)) :
    Rep (cntR G (z :: q)) := by
  have hp : G.Plain := geo.base.base.plain
  have hcub : G.Quasicubic (z :: q) := geo.base.base.quasicubic
  have hcyc : IsCyclicChain (fun a b => b = G.node a) (z :: q) := geo.base.cycle
  have hnd : (z :: q).Nodup := geo.base.nodup
  have hplanar : G.Planar := geo.planar
  have hez : G.edge z ≠ z := hp.edge_ne z
  have hzmem : z ∈ z :: q := List.mem_cons_self
  have hglast : G.node (q.getLastD z) = z := node_getLastD_cyclicChain hcyc
  have hlast : q.getLastD z = G.face (G.edge z) :=
    G.node.injective (hglast.trans (G.edgeK z).symm)
  have hqne : q ≠ [] := by
    rintro rfl
    exact hnid z (isCyclicChain_singleton.mp hcyc).symm
  obtain ⟨nz, q1, rfl⟩ : ∃ nz q1, q = nz :: q1 := by
    cases q with
    | nil => exact absurd rfl hqne
    | cons a t => exact ⟨a, t, rfl⟩
  have hnzdef : nz = G.node z := node_of_cyclicChain_cons hcyc
  have hcardH : Nat.card (Walkup (G.walkupN z) (contractDart G z hez)) ≤ n := by
    have h := card_contract (G := G) (z := z) (hez := hez)
    omega
  have hfe : G.face (G.edge z) ≠ z := face_edge_ne_z hp hnid
  rcases hfz with hfza | hfzb
  · -- Case (a): the face at `z` is degenerate, so `edge z = node z` is on the ring
    have hnzez : nz = G.edge z := by
      have h := hp.node_face z
      rw [hfza] at h
      rw [hnzdef]; exact h
    subst hnzez
    have hnd' : ((G.edge z) :: q1).Nodup := hnd.of_cons
    have hq1avoid : ∀ x ∈ q1, x ≠ z ∧ x ≠ G.edge z := by
      intro x hx
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem _ hx)
      · rintro rfl
        exact (List.nodup_cons.mp hnd').1 hx
    have hlast1 : q1.getLastD (G.edge z) = G.face (G.edge z) := by
      rw [← hlast, List.getLastD_cons]
    have hq1cyc : IsCyclicChain (fun a b => b = adjNode G z a) q1 := by
      have hchain1 : List.IsChain (fun a b => b = G.node a) q1 :=
        (List.isChain_cons.mp (List.isChain_cons_cons.mp hcyc.isChain).2).2
      cases q1 with
      | nil => simp
      | cons c t =>
        rw [isCyclicChain_cons]
        refine ⟨isChain_adjNode _ hchain1 hq1avoid, ?_⟩
        have hgl : (c :: t).getLast (List.cons_ne_nil c t) = G.face (G.edge z) := by
          rw [← getLastD_eq_getLast (c :: t) (List.cons_ne_nil c t) (G.edge z)]
          exact hlast1
        rw [hgl, adjNode_of_node_eq_z (G.edgeK z)]
        exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hcyc.isChain).2).1
    have hq1cub : ∀ x : D, x ≠ z → x ≠ G.edge z → x ∉ q1 →
        adjNode G z (adjNode G z (adjNode G z x)) = x ∧ adjNode G z x ≠ x := by
      intro x hx1 hx2 hx3
      have hxr : x ∉ z :: G.edge z :: q1 := by
        intro hc
        rcases List.mem_cons.mp hc with h | h
        · exact hx1 h
        · rcases List.mem_cons.mp h with h | h
          · exact hx2 h
          · exact hx3 h
      have hnr : ∀ y : D, y ∉ z :: G.edge z :: q1 → G.node y ∉ z :: G.edge z :: q1 :=
        fun y hy hc => hy ((node_mem_iff_mem hcyc y).mp hc)
      refine adjNode_cubic hp hcub hcyc hzmem hxr ?_ ?_ ?_
      · rw [hfza]; exact hx1
      · rw [hfza]
        intro hc
        exact hnr x hxr (by rw [hc]; exact hzmem)
      · rw [hfza]
        intro hc
        exact hnr _ (hnr x hxr) (by rw [hc]; exact hzmem)
    obtain ⟨s, hs⟩ := exists_lift_list (hez := hez) q1 hq1avoid
    have hgeoH : (contract G z hez).UcyclePlanarPlainQuasicubic s :=
      contract_geo hp hnid hplanar hs hq1cyc ((List.nodup_cons.mp hnd').2) hq1cub
    have htrace : ∀ k0 : D → Color, k0 (G.face (G.edge z)) = k0 (G.edge z) →
        rotTrace ((z :: G.edge z :: q1).map k0)
          = (k0 (G.edge z) + k0 z) :: (k0 z + k0 (G.edge z)) :: rotTrace (q1.map k0) := by
      intro k0 hk0
      refine rotTrace_map_cons_cons_eq k0 z (G.edge z) q1 ?_
      rw [hlast1]; exact hk0
    obtain ⟨ws, hws⟩ := rep_cntR_of_cntT _ s (ih _ (contract G z hez) s hcardH hgeoH)
    have hqs : ∀ (k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color) (cz cez : Color),
        q1.map (contractExtend k1 cz cez) = s.map k1 := by
      intro k1 cz cez
      rw [← hs, List.map_map]
      exact List.map_congr_left fun u _ => contractExtend_contractProj u
    refine ⟨ws.flatMap (fun w =>
      List.replicate (if G.face (G.edge z) = G.edge z then 4 else 1) (.skip :: .skip :: w) ++
      List.replicate (if G.face (G.edge z) = G.edge z then 4 else 1) (.push :: .pop0 :: w)),
      fun et => ?_⟩
    rw [sum_flatMap]
    rcases et with _ | ⟨c, _ | ⟨c', R⟩⟩
    · rw [cntR_short _ _ _ (by simp)]
      symm; refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
      simp [ind, matchg]
    · rw [cntR_short _ _ _ (by simp)]
      symm; refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
      cases c <;> simp [ind, matchg, matchStep]
    · have hk1 : ∀ k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color,
          (∑ p : Color × Color, if G.Coloring (contractExtend k1 p.1 p.2) ∧
            rotTrace ((z :: G.edge z :: q1).map (contractExtend k1 p.1 p.2)) = c :: c' :: R
              then 1 else 0)
          = (if G.face (G.edge z) = G.edge z then 4 else 1) *
            ((if (contract G z hez).Coloring k1 ∧ rotTrace (s.map k1) = R then 1 else 0) *
              (if c = c' ∧ c ≠ 0 then 1 else 0)) := by
        intro k1
        have hf1 : ∀ p : Color × Color, contractExtend k1 p.1 p.2 (G.face z) = p.1 := by
          intro p; rw [hfza]; exact contractExtend_z
        by_cases hfe' : G.face (G.edge z) = G.edge z
        · rw [ite_eq_left hfe']
          have key : ∀ p : Color × Color, (G.Coloring (contractExtend k1 p.1 p.2) ∧
              rotTrace ((z :: G.edge z :: q1).map (contractExtend k1 p.1 p.2)) = c :: c' :: R) ↔
              (((contract G z hez).Coloring k1 ∧ rotTrace (s.map k1) = R) ∧
                (p.1 ≠ p.2 ∧ p.2 + p.1 = c ∧ p.1 + p.2 = c')) := by
            intro p
            have hf2 : contractExtend k1 p.1 p.2 (G.face (G.edge z))
                = contractExtend k1 p.1 p.2 (G.edge z) := by rw [hfe']
            rw [coloring_ext_iff hp hnid, htrace _ hf2, contractExtend_z, contractExtend_ez, hqs]
            simp only [List.cons.injEq]
            constructor
            · rintro ⟨⟨h1, h2, -, -⟩, h3, h4, h5⟩; exact ⟨⟨h1, h5⟩, h2, h3, h4⟩
            · rintro ⟨⟨h1, h5⟩, h2, h3, h4⟩
              exact ⟨⟨h1, h2, hf1 p, by rw [hf2, contractExtend_ez]⟩, h3, h4, h5⟩
          rw [Finset.sum_congr rfl fun p _ => ite_one_of_iff (key p), ← Finset.mul_sum, colA4]; ring
        · rw [ite_eq_right hfe']
          have hf2 : ∀ p : Color × Color, contractExtend k1 p.1 p.2 (G.face (G.edge z))
              = contractExtend k1 0 0 (G.face (G.edge z)) :=
            fun p => contractExtend_eq_of_ne k1 _ _ _ _ hfe hfe'
          have key : ∀ p : Color × Color, (G.Coloring (contractExtend k1 p.1 p.2) ∧
              rotTrace ((z :: G.edge z :: q1).map (contractExtend k1 p.1 p.2)) = c :: c' :: R) ↔
              (((contract G z hez).Coloring k1 ∧ rotTrace (s.map k1) = R) ∧
                (p.1 ≠ p.2 ∧ p.2 = contractExtend k1 0 0 (G.face (G.edge z)) ∧
                  p.2 + p.1 = c ∧ p.1 + p.2 = c')) := by
            intro p
            rw [coloring_ext_iff hp hnid]
            constructor
            · rintro ⟨⟨h1, h2, -, h4⟩, h5⟩
              rw [htrace _ (by rw [h4, contractExtend_ez]), contractExtend_z, contractExtend_ez,
                hqs] at h5
              simp only [List.cons.injEq] at h5
              rw [hf2] at h4
              exact ⟨⟨h1, h5.2.2⟩, h2, h4.symm, h5.1, h5.2.1⟩
            · rintro ⟨⟨h1, h5⟩, h2, h4, h6, h7⟩
              have h4' : contractExtend k1 p.1 p.2 (G.face (G.edge z)) = p.2 := by rw [hf2, h4]
              refine ⟨⟨h1, h2, hf1 p, h4'⟩, ?_⟩
              rw [htrace _ (by rw [h4', contractExtend_ez]), contractExtend_z, contractExtend_ez,
                hqs, h6, h7, h5]
          rw [Finset.sum_congr rfl fun p _ => ite_one_of_iff (key p), ← Finset.mul_sum, colA]; ring
      unfold cntR
      rw [sum_cEquiv]
      trans ∑ k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color,
        (if G.face (G.edge z) = G.edge z then 4 else 1) *
          ((if (contract G z hez).Coloring k1 ∧ rotTrace (s.map k1) = R then 1 else 0) *
            (if c = c' ∧ c ≠ 0 then 1 else 0))
      · exact Finset.sum_congr rfl fun k1 _ => by convert hk1 k1
      simp only [List.map_append, List.sum_append, sum_replicate_map, ← mul_add, dup_ind]
      rw [List.sum_map_mul_left]
      simp only [mul_comm (if c = c' ∧ c ≠ 0 then 1 else 0) (ind _)]
      simp only [List.sum_map_mul_right]
      rw [← hws R]
      unfold cntR
      rw [← Finset.mul_sum, Finset.sum_mul]
  · -- Case (b): the face at `z` leaves the ring
    have hfzz : G.face z ≠ z := fun hc => hfzb (by rw [hc]; exact hzmem)
    have hfzez : G.face z ≠ G.edge z := by
      intro hc
      have h := hp.node_face z
      rw [hc] at h
      exact hnid (G.edge z) h
    have hezr : G.edge z ∉ z :: nz :: q1 := by
      intro hc
      exact hfzb ((node_mem_iff_mem hcyc (G.face z)).mp (by rw [hp.node_face z]; exact hc))
    have hnezr : G.node (G.edge z) ∉ z :: nz :: q1 := fun hc =>
      hezr ((node_mem_iff_mem hcyc (G.edge z)).mp hc)
    have hnezz : G.node (G.edge z) ≠ z := fun hc => hnezr (by rw [hc]; exact hzmem)
    have hnezez : G.node (G.edge z) ≠ G.edge z := hnid (G.edge z)
    have hnodenez : G.node (G.node (G.edge z)) = G.face z := by
      have h := hcub.node_node_node hfzb
      rw [hp.node_face z] at h
      exact h
    have hfznez : G.face z ≠ G.node (G.edge z) := by
      intro hc
      rw [← hc] at hnodenez
      exact hnid _ hnodenez
    have hq'avoid : ∀ x ∈ (G.node (G.edge z) :: G.face z :: nz :: q1),
        x ≠ z ∧ x ≠ G.edge z := by
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · rw [h]; exact ⟨hnezz, hnezez⟩
      · rcases List.mem_cons.mp h with h2 | h2
        · rw [h2]; exact ⟨hfzz, hfzez⟩
        · refine ⟨fun hc => ?_, fun hc => ?_⟩
          · apply (List.nodup_cons.mp hnd).1
            rw [← hc]; exact h2
          · apply hezr
            rw [← hc]; exact List.mem_cons_of_mem _ h2
    have hq'nodup : (G.node (G.edge z) :: G.face z :: nz :: q1).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, (List.nodup_cons.mp hnd).2⟩⟩
      · intro hc
        rcases List.mem_cons.mp hc with heq | hc2
        · exact hfznez heq.symm
        · exact hnezr (List.mem_cons_of_mem _ hc2)
      · exact fun hc => hfzb (List.mem_cons_of_mem _ hc)
    have hq'cyc : IsCyclicChain (fun a b => b = adjNode G z a)
        (G.node (G.edge z) :: G.face z :: nz :: q1) := by
      rw [isCyclicChain_cons]
      refine ⟨?_, ?_⟩
      · rw [List.isChain_cons_cons]
        refine ⟨?_, ?_⟩
        · rw [adjNode_eq_node (by rw [hnodenez]; exact hfzz) (by rw [hnodenez]; exact hfzez),
            hnodenez]
        · rw [List.isChain_cons_cons]
          refine ⟨?_, ?_⟩
          · rw [adjNode_of_node_eq_ez (by rw [hp.node_face z]; exact hez) (hp.node_face z)]
            exact hnzdef
          · exact isChain_adjNode _ (List.isChain_cons_cons.mp hcyc.isChain).2
              fun x hx => hq'avoid x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      · have hgl : (G.node (G.edge z) :: G.face z :: nz :: q1).getLast (by simp)
            = G.face (G.edge z) := by
          rw [← getLastD_eq_getLast _ _ z, List.getLastD_cons, List.getLastD_cons]
          exact hlast
        rw [hgl, adjNode_of_node_eq_z (G.edgeK z)]
    have hq'cub : ∀ x : D, x ≠ z → x ≠ G.edge z →
        x ∉ (G.node (G.edge z) :: G.face z :: nz :: q1) →
        adjNode G z (adjNode G z (adjNode G z x)) = x ∧ adjNode G z x ≠ x := by
      intro x hx1 hx2 hx3
      have hxnez : x ≠ G.node (G.edge z) := fun hc => hx3 (by rw [hc]; exact List.mem_cons_self)
      have hxfz : x ≠ G.face z := fun hc =>
        hx3 (by rw [hc]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      have hxq : x ∉ nz :: q1 := fun hc =>
        hx3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
      have hxr : x ∉ z :: nz :: q1 := by
        intro hc
        rcases List.mem_cons.mp hc with heq | hc2
        · exact hx1 heq
        · exact hxq hc2
      refine adjNode_cubic hp hcub hcyc hzmem hxr hxfz ?_ ?_
      · intro hc
        exact hxnez (G.node.injective (hc.trans hnodenez.symm))
      · intro hc
        exact hx2 (G.node.injective (G.node.injective (hc.trans hnodenez.symm)))
    obtain ⟨s, hs⟩ := exists_lift_list (hez := hez)
      (G.node (G.edge z) :: G.face z :: nz :: q1) hq'avoid
    have hgeoH : (contract G z hez).UcyclePlanarPlainQuasicubic s :=
      contract_geo hp hnid hplanar hs hq'cyc hq'nodup hq'cub
    have htraceOld : ∀ k0 : D → Color, k0 (G.face (G.edge z)) = k0 (G.edge z) →
        rotTrace ((z :: nz :: q1).map k0)
          = (k0 (G.edge z) + k0 z) :: pairmap (· + ·) (k0 z) ((nz :: q1).map k0) := by
      intro k0 h
      rw [rotTrace_map_cons, hlast, h]
    have htraceNew : ∀ k0 : D → Color, k0 (G.face (G.edge z)) = k0 (G.edge z) →
        rotTrace ((G.node (G.edge z) :: G.face z :: nz :: q1).map k0)
          = (k0 (G.edge z) + k0 (G.node (G.edge z)))
            :: (k0 (G.node (G.edge z)) + k0 (G.face z))
            :: pairmap (· + ·) (k0 (G.face z)) ((nz :: q1).map k0) := by
      intro k0 h
      rw [rotTrace_map_cons_cons, List.getLastD_cons, ← List.getLastD_cons (a := z), hlast, h]
    obtain ⟨ws, hws⟩ := rep_cntR_of_cntT _ s (ih _ (contract G z hez) s hcardH hgeoH)
    have hfezmem : G.face (G.edge z) ∈ G.node (G.edge z) :: G.face z :: nz :: q1 := by
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      rw [← hlast, getLastD_eq_getLast _ (List.cons_ne_nil _ _)]
      exact List.getLast_mem _
    have hfezez : G.face (G.edge z) ≠ G.edge z := (hq'avoid _ hfezmem).2
    have hL : ∀ (k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color) (cz cez : Color),
        (nz :: q1).map (contractExtend k1 cz cez) = (nz :: q1).map (contractExtend k1 0 0) := by
      intro k1 cz cez
      refine List.map_congr_left fun x hx => ?_
      have := hq'avoid x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      exact contractExtend_eq_of_ne k1 _ _ _ _ this.1 this.2
    have hsk : ∀ (k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color) (cz cez : Color),
        s.map k1 = (G.node (G.edge z) :: G.face z :: nz :: q1).map (contractExtend k1 cz cez) := by
      intro k1 cz cez
      rw [← hs, List.map_map]
      exact (List.map_congr_left fun u _ => contractExtend_contractProj u).symm
    -- the values the lift is forced to take
    have hX1 : ∀ (k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color) (cz cez : Color),
        contractExtend k1 cz cez (G.face z) = contractExtend k1 0 0 (G.face z) :=
      fun k1 _ _ => contractExtend_eq_of_ne k1 _ _ _ _ hfzz hfzez
    have hX2 : ∀ (k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color) (cz cez : Color),
        contractExtend k1 cz cez (G.face (G.edge z)) = contractExtend k1 0 0 (G.face (G.edge z)) :=
      fun k1 _ _ => contractExtend_eq_of_ne k1 _ _ _ _ hfe hfezez
    have hY : ∀ (k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color) (cz cez : Color),
        contractExtend k1 cz cez (G.node (G.edge z)) = contractExtend k1 0 0 (G.node (G.edge z)) :=
      fun k1 _ _ => contractExtend_eq_of_ne k1 _ _ _ _ hnezz hnezez
    -- the contracted ring trace of `k1`
    have hRT : ∀ k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color,
        rotTrace (s.map k1) =
          (contractExtend k1 0 0 (G.face (G.edge z)) + contractExtend k1 0 0 (G.node (G.edge z)))
          :: (contractExtend k1 0 0 (G.node (G.edge z)) + contractExtend k1 0 0 (G.face z))
          :: pairmap (· + ·) (contractExtend k1 0 0 (G.face z))
              ((nz :: q1).map (contractExtend k1 0 0)) := by
      intro k1
      set X1 := contractExtend k1 0 0 (G.face z)
      set X2 := contractExtend k1 0 0 (G.face (G.edge z))
      rw [hsk k1 X1 X2, htraceNew _ (by rw [hX2, contractExtend_ez]), contractExtend_ez, hY,
        hX1, hL]
    refine ⟨ws.flatMap bWords, fun et => ?_⟩
    rw [sum_flatMap]
    rcases et with _ | ⟨c, R⟩
    · rw [cntR_short _ _ _ (by simp)]
      symm; refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
      exact bWords_nil w
    · simp only [bWords_sum]
      unfold pairCount
      rw [sum_list_finset]
      simp only [sum_list_ite]
      simp only [← hws]
      -- both sides as sums over colorings of the contracted map
      have hG : ∀ k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color,
          (∑ p : Color × Color, if G.Coloring (contractExtend k1 p.1 p.2) ∧
            rotTrace ((z :: nz :: q1).map (contractExtend k1 p.1 p.2)) = c :: R then 1 else 0)
          = (if (contract G z hez).Coloring k1 ∧
                pairmap (· + ·) (contractExtend k1 0 0 (G.face z))
                  ((nz :: q1).map (contractExtend k1 0 0)) = R then 1 else 0) *
            (if contractExtend k1 0 0 (G.face z) ≠ contractExtend k1 0 0 (G.face (G.edge z)) ∧
                contractExtend k1 0 0 (G.face (G.edge z)) + contractExtend k1 0 0 (G.face z) = c
              then 1 else 0) := by
        intro k1
        have key : ∀ p : Color × Color, (G.Coloring (contractExtend k1 p.1 p.2) ∧
            rotTrace ((z :: nz :: q1).map (contractExtend k1 p.1 p.2)) = c :: R) ↔
            (((contract G z hez).Coloring k1 ∧
                pairmap (· + ·) (contractExtend k1 0 0 (G.face z))
                  ((nz :: q1).map (contractExtend k1 0 0)) = R) ∧
              (p.1 ≠ p.2 ∧ p.1 = contractExtend k1 0 0 (G.face z) ∧
                p.2 = contractExtend k1 0 0 (G.face (G.edge z)) ∧ p.2 + p.1 = c)) := by
          intro p
          rw [coloring_ext_iff hp hnid, hX1, hX2]
          constructor
          · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
            rw [htraceOld _ (by rw [hX2, h4, contractExtend_ez]), contractExtend_z,
              contractExtend_ez, hL] at h5
            simp only [List.cons.injEq] at h5
            exact ⟨⟨h1, by rw [h3]; exact h5.2⟩, h2, h3.symm, h4.symm, h5.1⟩
          · rintro ⟨⟨h1, h5⟩, h2, h3, h4, h6⟩
            refine ⟨⟨h1, h2, h3.symm, h4.symm⟩, ?_⟩
            rw [htraceOld _ (by rw [hX2, ← h4, contractExtend_ez]), contractExtend_z,
              contractExtend_ez, hL, h6, h3, h5]
        rw [Finset.sum_congr rfl fun p _ => ite_one_of_iff (key p), ← Finset.mul_sum, colB3]
      have hH : ∀ k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color,
          (∑ ab : Color × Color, if ab.1 ≠ ab.2 ∧ ab.1 + ab.2 = c then
              (if (contract G z hez).Coloring k1 ∧ rotTrace (s.map k1) = ab.1 :: ab.2 :: R
                then 1 else 0) else 0)
          = (if (contract G z hez).Coloring k1 ∧
                pairmap (· + ·) (contractExtend k1 0 0 (G.face z))
                  ((nz :: q1).map (contractExtend k1 0 0)) = R then 1 else 0) *
            (if contractExtend k1 0 0 (G.face z) ≠ contractExtend k1 0 0 (G.face (G.edge z)) ∧
                contractExtend k1 0 0 (G.face (G.edge z)) + contractExtend k1 0 0 (G.face z) = c
              then 1 else 0) := by
        intro k1
        have key : ∀ ab : Color × Color, ((ab.1 ≠ ab.2 ∧ ab.1 + ab.2 = c) ∧
            ((contract G z hez).Coloring k1 ∧ rotTrace (s.map k1) = ab.1 :: ab.2 :: R)) ↔
            (((contract G z hez).Coloring k1 ∧
                pairmap (· + ·) (contractExtend k1 0 0 (G.face z))
                  ((nz :: q1).map (contractExtend k1 0 0)) = R) ∧
              (ab.1 ≠ ab.2 ∧ ab.1 + ab.2 = c ∧
                ab.1 = contractExtend k1 0 0 (G.face (G.edge z))
                  + contractExtend k1 0 0 (G.node (G.edge z)) ∧
                ab.2 = contractExtend k1 0 0 (G.node (G.edge z))
                  + contractExtend k1 0 0 (G.face z))) := by
          intro ab
          rw [hRT k1]
          simp only [List.cons.injEq]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩; exact ⟨⟨h3, h6⟩, h1, h2, h4.symm, h5.symm⟩
          · rintro ⟨⟨h3, h6⟩, h1, h2, h4, h5⟩; exact ⟨⟨h1, h2⟩, h3, h4.symm, h5.symm, h6⟩
        have e1 : ∀ ab : Color × Color, (if ab.1 ≠ ab.2 ∧ ab.1 + ab.2 = c then
              (if (contract G z hez).Coloring k1 ∧ rotTrace (s.map k1) = ab.1 :: ab.2 :: R
                then (1 : ℕ) else 0) else 0)
            = if ((ab.1 ≠ ab.2 ∧ ab.1 + ab.2 = c) ∧
                ((contract G z hez).Coloring k1 ∧ rotTrace (s.map k1) = ab.1 :: ab.2 :: R))
              then 1 else 0 := fun ab => by
          by_cases h1 : ab.1 ≠ ab.2 ∧ ab.1 + ab.2 = c <;> simp [h1]
        simp only [e1]
        rw [Finset.sum_congr rfl fun p _ => ite_one_of_iff (key p), ← Finset.mul_sum, colB]
        congr 1
        exact if_congr (colB2 _ _ _ _) rfl rfl
      unfold cntR
      rw [sum_cEquiv]
      trans ∑ k1 : Walkup (G.walkupN z) (contractDart G z hez) → Color,
          (if (contract G z hez).Coloring k1 ∧
                pairmap (· + ·) (contractExtend k1 0 0 (G.face z))
                  ((nz :: q1).map (contractExtend k1 0 0)) = R then 1 else 0) *
            (if contractExtend k1 0 0 (G.face z) ≠ contractExtend k1 0 0 (G.face (G.edge z)) ∧
                contractExtend k1 0 0 (G.face (G.edge z)) + contractExtend k1 0 0 (G.face z) = c
              then 1 else 0)
      · exact Finset.sum_congr rfl fun k1 _ => by convert hG k1
      · rw [Finset.sum_congr rfl fun ab _ => ite_sum_zero _ _, Finset.sum_comm]
        exact Finset.sum_congr rfl fun k1 _ => (hH k1).symm

end

end Count
end FourColor

namespace FourColor
namespace Count

open Color Hypermap

universe u

noncomputable section

/-- The counting Kempe theorem, by induction on the number of darts. -/
theorem rep_of_card_le : ∀ (n : ℕ) (D : Type u) [Fintype D] [DecidableEq D]
    (G : Hypermap D) (r : List D), Nat.card D ≤ n →
    G.UcyclePlanarPlainQuasicubic r → Rep (cntT G r) := by
  intro n
  induction n with
  | zero =>
    intro D _ _ G r hcard _
    have hc0 : Fintype.card D = 0 := by rw [← Nat.card_eq_fintype_card]; omega
    have hem : IsEmpty D := Fintype.card_eq_zero_iff.mp hc0
    obtain rfl : r = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ => hem.elim a
    -- one function `D → Color`, a coloring, with trace `[]`
    refine ⟨List.replicate (cntT G [] []) [], fun et => ?_⟩
    rw [sum_replicate_map]
    cases et with
    | nil => simp [ind, matchg]
    | cons e et =>
      simp only [ind, matchg, Bool.false_eq_true, ↓reduceIte, mul_zero]
      unfold cntT
      refine Finset.sum_eq_zero fun k _ => if_neg ?_
      rintro ⟨-, h⟩
      simp [trace] at h
  | succ n ih =>
    intro D _ _ G r hcard geo
    by_cases hcol : ∃ k : D → Color, G.Coloring k
    · obtain ⟨k0, hk0⟩ := hcol
      have hnid : ∀ x : D, G.node x ≠ x := hk0.node_ne
      match r with
      | [] =>
        refine ⟨List.replicate (cntT G [] []) [], fun et => ?_⟩
        rw [sum_replicate_map]
        cases et with
        | nil => simp [ind, matchg]
        | cons e et =>
          simp only [ind, matchg, Bool.false_eq_true, ↓reduceIte, mul_zero]
          unfold cntT
          refine Finset.sum_eq_zero fun k _ => if_neg ?_
          rintro ⟨-, h⟩
          simp [trace] at h
      | x :: t =>
        obtain ⟨z, hzr, hzf⟩ := exists_ring_dart geo.planar geo.base.base.plain geo.base.cycle
          (List.mem_cons_self (a := x) (l := t))
        obtain ⟨i, p, hip⟩ := exists_rotate_rotate_one_eq_cons hzr
        refine rep_cntT_of_rotate G _ i ?_
        rw [cntT_eq_cntR G hip]
        have geo' : G.UcyclePlanarPlainQuasicubic (z :: p) := hip ▸ (geo.rotate i).rotate 1
        have hzf' : G.face z = z ∨ G.face z ∉ (z :: p) := by
          rcases hzf with h | h
          · exact Or.inl h
          · refine Or.inr ?_
            rw [← hip]
            simpa only [List.mem_rotate] using h
        exact count_step ih hcard geo' hnid hzf'
    · refine ⟨[], fun et => ?_⟩
      simp only [List.map_nil, List.sum_nil]
      unfold cntT
      refine Finset.sum_eq_zero fun k _ => if_neg ?_
      rintro ⟨hk, -⟩
      exact hcol ⟨k, hk⟩

end

end Count
end FourColor

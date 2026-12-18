import FourColor.Genred.FlipUnflip

/-!
# Contract rings of a contract that is non-sparse at one node

GENERAL TOOL.  Let `d` be a dart at a node `(d, a1, a2)` of order three, and let
the contract `cc` contain the two other E-links of that node (`a1`, `a2`), as
Franklin's merge does (it contracts two sides of the triangle `h, X, Y`).  Such a
contract is not node-simple, so the port's ring argument does not apply.

`contractRing_avoid`: every contract ring of `cc` that avoids the third E-link
`d` is a contract ring of one of three *node-simple-at-that-node* contracts:
* `ccA` = `cc` without the E-link of `a2`,
* `ccB` = `cc` without the E-link of `a1`,
* `ccC` = `cc` without both, plus the E-link of `d` (shortcut through the chord `d`).
So if none of those has a contract ring (which the existing Lemma A/B machinery
can give, as they are sparse there), every contract ring of `cc` runs through `d`.

Purely combinatorial: no planarity, only plain + bridgeless + the node of order 3
and `edge a1 ≠ a2` (no loop at the node).
-/

set_option autoImplicit false

namespace FourColor.Hypermap

open Equiv Equiv.Perm

variable {D : Type*} {G : Hypermap D}

/-- Rotate a list so that a chosen member comes first. -/
theorem exists_rotate_head {q : List D} {y : D} (hy : y ∈ q) : ∃ n t, q.rotate n = y :: t := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hy
  exact ⟨s.length, t ++ s, by rw [List.rotate_append_length_eq]; rfl⟩

/-- A face-simple `Rlink` cycle all of whose darts but `y` are contracted is a
contract ring, after rotating `y` to the front. -/
theorem contractRing_of_cycle (hp : G.Plain) {cc q : List D} (hs : G.Scycle G.Rlink q)
    (hpr : G.ProperRing q) {y : D} (hy : y ∈ q)
    (hmem : ∀ z ∈ q, z ≠ y → z ∈ G.insertE cc) : ∃ q', G.ContractRing cc q' := by
  obtain ⟨n, t, hn⟩ := exists_rotate_head hy
  have hs' : G.Scycle G.Rlink (q.rotate n) := scycle_rotate.mpr hs
  have hnd := hs'.nodup
  rw [hn] at hs' hnd
  refine ⟨y :: t, hs', ?_, fun z hz => ?_⟩
  · rw [← hn]; exact (properRing_rotate hp).mpr hpr
  · have hzq : z ∈ q := by
      have : z ∈ q.rotate n := by rw [hn]; exact List.mem_cons_of_mem _ hz
      exact List.mem_rotate.mp this
    have hzy : z ≠ y := fun e => (List.nodup_cons.mp hnd).1 (e ▸ hz)
    exact hmem z hzq hzy

/-- Replacing the first two darts `p, w` of an `Rlink` cycle by one dart `c`
in the face of `p` whose E-link lands in the face where `w`'s does. -/
theorem isCyclicChain_shortcut {p w c y : D} {v : List D}
    (hq : IsCyclicChain G.Rlink (p :: w :: y :: v))
    (hpc : G.CFace p c) (hwc : G.CFace (G.edge c) (G.edge w)) :
    IsCyclicChain G.Rlink (c :: y :: v) := by
  rw [isCyclicChain_cons] at hq ⊢
  obtain ⟨hch, hlast⟩ := hq
  rw [List.isChain_cons_cons, List.isChain_cons_cons] at hch
  refine ⟨List.isChain_cons_cons.mpr ⟨?_, hch.2.2⟩, ?_⟩
  · exact hwc.trans hch.2.1
  · have e1 : (p :: w :: y :: v).getLast (List.cons_ne_nil _ _)
        = (y :: v).getLast (List.cons_ne_nil _ _) := by
      rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (List.cons_ne_nil _ _)]
    have e2 : (c :: y :: v).getLast (List.cons_ne_nil _ _)
        = (y :: v).getLast (List.cons_ne_nil _ _) := by
      rw [List.getLast_cons (List.cons_ne_nil _ _)]
    rw [e1] at hlast; rw [e2]
    exact hlast.trans hpc

theorem simple_shortcut {p w c : D} {v : List D} (hs : G.Simple (p :: w :: v))
    (hpc : G.CFace p c) : G.Simple (c :: v) := by
  rw [simple_cons] at hs ⊢
  obtain ⟨hnb, hs2⟩ := hs
  rw [simple_cons] at hs2
  refine ⟨fun ⟨y, hy, hcy⟩ => hnb ⟨y, List.mem_cons_of_mem _ hy, hpc.trans hcy⟩, hs2.2⟩

variable [DecidableEq D] {d : D}

/-- **Contract rings of a contract that is non-sparse at one node.** -/
theorem contractRing_avoid (hp : G.Plain) (hbr : G.Bridgeless) {d a1 a2 : D}
    (h1 : G.node d = a1) (h2 : G.node a1 = a2) (h3 : G.node a2 = d)
    (hl : G.edge a1 ≠ a2)
    {cc ccA ccB ccC : List D}
    (hA : ∀ z ∈ G.insertE cc, z ≠ a2 → z ≠ G.edge a2 → z ∈ G.insertE ccA)
    (hB : ∀ z ∈ G.insertE cc, z ≠ a1 → z ≠ G.edge a1 → z ∈ G.insertE ccB)
    (hC : ∀ z ∈ G.insertE cc, z ≠ a1 → z ≠ G.edge a1 → z ≠ a2 → z ≠ G.edge a2 →
      z ∈ G.insertE ccC)
    (hCd : d ∈ G.insertE ccC)
    (hnoA : ∀ q, ¬ G.ContractRing ccA q) (hnoB : ∀ q, ¬ G.ContractRing ccB q)
    (hnoC : ∀ q, ¬ G.ContractRing ccC q) :
    ∀ q, G.ContractRing cc q → d ∈ q ∨ G.edge d ∈ q := by
  intro q hq
  by_contra hav
  push Not at hav
  obtain ⟨hdq, hedq⟩ := hav
  have hCed : G.edge d ∈ G.insertE ccC := edge_mem_insertE' hp hCd
  -- the three face facts at the node
  have fd : G.CFace (G.edge d) a2 := by
    have := G.cface_face (G.edge d); rwa [face_edge_eq h3] at this
  have f1 : G.CFace (G.edge a1) d := by
    have := G.cface_face (G.edge a1); rwa [face_edge_eq h1] at this
  have f2 : G.CFace (G.edge a2) a1 := by
    have := G.cface_face (G.edge a2); rwa [face_edge_eq h2] at this
  have hsim := hq.scycle.simple
  have hnd := hq.scycle.nodup
  have tailq : ∀ z ∈ q.tail, z ∈ q := fun z hz => List.mem_of_mem_tail hz
  -- the two easy cases: one side of the node is not used
  by_cases hA' : a2 ∉ q ∧ G.edge a2 ∉ q
  · exact hnoA q ⟨hq.scycle, hq.proper, fun z hz => hA z (hq.tail_mem z hz)
      (fun e => hA'.1 (e ▸ tailq z hz)) (fun e => hA'.2 (e ▸ tailq z hz))⟩
  by_cases hB' : a1 ∉ q ∧ G.edge a1 ∉ q
  · exact hnoB q ⟨hq.scycle, hq.proper, fun z hz => hB z (hq.tail_mem z hz)
      (fun e => hB'.1 (e ▸ tailq z hz)) (fun e => hB'.2 (e ▸ tailq z hz))⟩
  -- q's head is its only possibly uncontracted dart
  obtain ⟨x, t, rfl⟩ : ∃ x t, q = x :: t := by
    rcases q with _ | ⟨x, t⟩
    · exact hq.proper.elim
    · exact ⟨x, t, rfl⟩
  have hctr : ∀ z ∈ x :: t, z ≠ x → z ∈ G.insertE cc := fun z hz hzx =>
    hq.tail_mem z ((List.mem_cons.mp hz).resolve_left hzx)
  have hlen : 2 ≤ (x :: t).length := by
    rcases t with _ | ⟨y, t⟩
    · exact hq.proper.elim
    · simp
  -- successor function on the ring
  have hcyc := hq.scycle.1
  have succ : ∀ z (hz : z ∈ x :: t), G.Rlink z ((x :: t).next z hz) :=
    fun z hz => rel_next hcyc hnd hz
  have succ_inj : ∀ a (ha : a ∈ x :: t) b (hb : b ∈ x :: t),
      (x :: t).next a ha = (x :: t).next b hb → a = b := by
    intro a ha b hb e
    calc a = (x :: t).prev ((x :: t).next a ha) (List.next_mem _ _ _) :=
          (List.prev_next _ hnd a ha).symm
      _ = (x :: t).prev ((x :: t).next b hb) (List.next_mem _ _ _) := by simp only [e]
      _ = b := List.prev_next _ hnd b hb
  have hrot : ∀ {n : ℕ} {r : List D}, (x :: t).rotate n = r →
      G.Scycle G.Rlink r ∧ ∀ z, z ∈ r ↔ z ∈ x :: t := by
    intro n r hn
    refine ⟨hn ▸ scycle_rotate.mpr hq.scycle, fun z => ?_⟩
    rw [← hn]; exact List.mem_rotate
  -- every ring dart other than the head is contracted
  have finish : ∀ (c : D) (v : List D), c ∈ G.insertE ccC →
      G.Scycle G.Rlink (c :: v) → G.ProperRing (c :: v) → (∀ z ∈ v, z ∈ x :: t) →
      (∀ z ∈ v, z ≠ x → z ∈ G.insertE ccC) → False := by
    intro c v hc hs hpr hv hvC
    by_cases hx : x ∈ v
    · obtain ⟨q', hq'⟩ := contractRing_of_cycle hp hs hpr (List.mem_cons_of_mem _ hx)
        (fun z hz hzx => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hc
          · exact hvC z hz hzx)
      exact hnoC q' hq'
    · obtain ⟨q', hq'⟩ := contractRing_of_cycle hp hs hpr (List.mem_cons_self (a := c) (l := v))
        (fun z hz hzc => by
          rcases List.mem_cons.mp hz with rfl | hz
          · exact absurd rfl hzc
          · exact hvC z hz (fun e => hx (e ▸ hz)))
      exact hnoC q' hq'
  -- case (i): a1 and edge a2 are both on the ring, in the same face
  by_cases ci : a1 ∈ x :: t ∧ G.edge a2 ∈ x :: t
  · have e := hsim.eq_of_cface ci.2 ci.1 f2
    apply hl; rw [← e, hp.edge_edge]
  -- case (ii): a2 then a1 on the ring; shortcut through edge d
  by_cases cii : a1 ∈ x :: t ∧ a2 ∈ x :: t
  · obtain ⟨ha1, ha2⟩ := cii
    have na2 : (x :: t).next a2 ha2 = a1 := by
      have hr := succ a2 ha2
      exact hsim.eq_of_cface (List.next_mem _ _ _) ha1 (hr.symm.trans f2)
    obtain ⟨n, s0, hn⟩ := exists_rotate_head ha2
    obtain ⟨hsr, hmr⟩ := hrot hn
    rcases s0 with _ | ⟨y, v⟩
    · have h1 := congrArg List.length hn
      rw [List.length_rotate] at h1
      simp only [List.length_cons, List.length_nil] at h1 hlen; omega
    have hy : G.CFace a1 y := by
      have := (isCyclicChain_cons.mp hsr.1).1
      rw [List.isChain_cons_cons] at this
      exact (f2.symm.trans this.1)
    have hya : y = a1 := hsr.simple.eq_of_cface (by simp) ((hmr a1).mpr ha1) hy.symm
    subst y
    have hndr := hsr.nodup
    rcases v with _ | ⟨w, v⟩
    · -- the ring [a2, a1]: then d and edge d share a face
      have hl2 := (isCyclicChain_cons.mp hsr.1).2
      change G.Rlink _ _ at hl2
      exact hbr d ((f1.symm.trans hl2).trans fd.symm)
    have hcyc' := isCyclicChain_shortcut (c := G.edge d) hsr.1 fd.symm
      (by rw [hp.edge_edge]; exact f1.symm)
    have hs' : G.Scycle G.Rlink (G.edge d :: w :: v) := ⟨hcyc', simple_shortcut hsr.simple fd.symm⟩
    have hwq : ∀ z ∈ w :: v, z ∈ x :: t := fun z hz => (hmr z).mp (by simp [hz])
    refine finish (G.edge d) (w :: v) hCed hs' ?_ hwq ?_
    · rcases v with _ | ⟨u, v⟩
      · show G.edge (G.edge d) ≠ w
        rw [hp.edge_edge]; exact fun e => hdq (e ▸ hwq w (by simp))
      · trivial
    · intro z hz hzx
      have hzq := hwq z hz
      have hz1 : z ≠ a1 := fun e => by
        rw [List.nodup_cons, List.nodup_cons] at hndr; exact hndr.2.1 (e ▸ hz)
      have hz2 : z ≠ a2 := fun e => by
        rw [List.nodup_cons] at hndr; exact hndr.1 (e ▸ List.mem_cons_of_mem _ hz)
      refine hC z (hctr z hzq hzx) hz1 ?_ hz2 ?_
      · intro e
        have hsucc := succ z hzq
        have : (x :: t).next z hzq = a1 := by
          refine hsim.eq_of_cface (List.next_mem _ _ _) ha1 ?_
          have h' : G.Rlink (G.edge a1) ((x :: t).next z hzq) := by rw [← e]; exact hsucc
          change G.CFace (G.edge (G.edge a1)) _ at h'
          rw [hp.edge_edge] at h'; exact h'.symm
        exact hz2 (succ_inj z hzq a2 ha2 (this.trans na2.symm))
      · intro e
        exact hz1 (hsim.eq_of_cface hzq ha1 (e ▸ f2))
  -- case (iii): edge a1 then edge a2 on the ring; shortcut through d
  by_cases ciii : G.edge a1 ∈ x :: t ∧ G.edge a2 ∈ x :: t
  · obtain ⟨he1, he2⟩ := ciii
    have ne1 : (x :: t).next (G.edge a1) he1 = G.edge a2 := by
      have hr := succ _ he1
      change G.CFace (G.edge (G.edge a1)) _ at hr
      rw [hp.edge_edge] at hr
      exact hsim.eq_of_cface (List.next_mem _ _ _) he2 (hr.symm.trans f2.symm)
    obtain ⟨n, s0, hn⟩ := exists_rotate_head he1
    obtain ⟨hsr, hmr⟩ := hrot hn
    rcases s0 with _ | ⟨y, v⟩
    · have h1 := congrArg List.length hn
      rw [List.length_rotate] at h1
      simp only [List.length_cons, List.length_nil] at h1 hlen; omega
    have hy : G.CFace a1 y := by
      have := (isCyclicChain_cons.mp hsr.1).1
      rw [List.isChain_cons_cons] at this
      have h' := this.1
      change G.CFace (G.edge (G.edge a1)) y at h'
      rwa [hp.edge_edge] at h'
    have hya : y = G.edge a2 := hsr.simple.eq_of_cface (by simp) ((hmr _).mpr he2)
      (hy.symm.trans f2.symm)
    subst y
    have hndr := hsr.nodup
    rcases v with _ | ⟨w, v⟩
    · have hl2 := (isCyclicChain_cons.mp hsr.1).2
      change G.Rlink _ _ at hl2
      change G.CFace (G.edge (G.edge a2)) (G.edge a1) at hl2
      rw [hp.edge_edge] at hl2
      have : G.CFace (G.edge d) d := (fd.trans hl2).trans f1
      exact hbr (G.edge d) (by rw [hp.edge_edge]; exact this)
    have hcyc' := isCyclicChain_shortcut (c := d) hsr.1 f1
      (by rw [hp.edge_edge]; exact fd)
    have hs' : G.Scycle G.Rlink (d :: w :: v) := ⟨hcyc', simple_shortcut hsr.simple f1⟩
    have hwq : ∀ z ∈ w :: v, z ∈ x :: t := fun z hz => (hmr z).mp (by simp [hz])
    refine finish d (w :: v) hCd hs' ?_ hwq ?_
    · rcases v with _ | ⟨u, v⟩
      · show G.edge d ≠ w
        exact fun e => hedq (e ▸ hwq w (by simp))
      · trivial
    · intro z hz hzx
      have hzq := hwq z hz
      have hz1 : z ≠ G.edge a2 := fun e => by
        rw [List.nodup_cons, List.nodup_cons] at hndr; exact hndr.2.1 (e ▸ hz)
      have hz2 : z ≠ G.edge a1 := fun e => by
        rw [List.nodup_cons] at hndr; exact hndr.1 (e ▸ List.mem_cons_of_mem _ hz)
      refine hC z (hctr z hzq hzx) ?_ hz2 ?_ hz1
      · intro e
        exact hz1 (hsim.eq_of_cface hzq he2 (e ▸ f2.symm))
      · intro e
        have hsucc := succ z hzq
        have : (x :: t).next z hzq = G.edge a2 := by
          refine hsim.eq_of_cface (List.next_mem _ _ _) he2 ?_
          have h' : G.Rlink a2 ((x :: t).next z hzq) := by rw [← e]; exact hsucc
          exact h'.symm
        exact hl ((succ_inj _ he1 z hzq (ne1.trans this.symm)).trans e)
  -- case (iv): edge a1 and a2 on the ring: their successors share face h
  have he1 : G.edge a1 ∈ x :: t := by
    rcases not_and_or.mp hB' with h | h
    · exact (not_not.mp h) |> fun h => absurd ⟨h, (not_and_or.mp hA').elim
        (fun h' => not_not.mp h') (fun h' => absurd ⟨h, not_not.mp h'⟩ ci)⟩ cii
    · exact not_not.mp h
  have ha2 : a2 ∈ x :: t := by
    rcases not_and_or.mp hA' with h | h
    · exact not_not.mp h
    · exact absurd ⟨he1, not_not.mp h⟩ ciii
  have s1 := succ _ he1
  change G.CFace (G.edge (G.edge a1)) _ at s1
  rw [hp.edge_edge] at s1
  have s2 : G.CFace a1 ((x :: t).next a2 ha2) := f2.symm.trans (succ a2 ha2)
  have e := hsim.eq_of_cface (List.next_mem _ _ _) (List.next_mem _ _ _) (s1.symm.trans s2)
  exact hl (succ_inj _ he1 a2 ha2 e)

omit [DecidableEq D] in
theorem isCyclicChain_of_parts {R : D → D → Prop} {c : D} {l : List D} (hl : l ≠ [])
    (h0 : ∀ y ∈ l.head?, R c y) (hch : List.IsChain R l) (hlast : ∀ y ∈ l.getLast?, R y c) :
    IsCyclicChain R (c :: l) := by
  obtain ⟨y, l', rfl⟩ : ∃ y l', l = y :: l' := by
    rcases l with _ | ⟨y, l'⟩
    · exact absurd rfl hl
    · exact ⟨y, l', rfl⟩
  refine isCyclicChain_cons.mpr ⟨List.isChain_cons_cons.mpr ⟨h0 y rfl, hch⟩, ?_⟩
  rw [List.getLast_cons (List.cons_ne_nil _ _)]
  exact hlast _ (List.getLast?_eq_some_getLast _)

omit [DecidableEq D] in
theorem getLast?_mem' {l : List D} {y : D} (h : y ∈ l.getLast?) : y ∈ l :=
  List.mem_of_mem_getLast? h

omit [DecidableEq D] in
theorem head?_mem' {l : List D} {y : D} (h : y ∈ l.head?) : y ∈ l :=
  List.mem_of_mem_head? h

/-- Common facts at the flipped dart. -/
structure FlipFaces (G : Hypermap D) (d : D) : Prop where
  db2 : G.CFace d (G.fb2 d)
  eb2 : G.CFace (G.edge (G.fb2 d)) (G.fb1 d)
  ea1 : G.CFace (G.edge (G.fa1 d)) (G.fb2 d)
  b2b1 : ¬ G.CFace (G.fb2 d) (G.fb1 d)
  b2a1 : ¬ G.CFace (G.fb2 d) (G.fa1 d)

theorem FlipOK.faces (h : G.FlipOK d) (hp : G.Plain) (hbr : G.Bridgeless) : G.FlipFaces d := by
  have db2 : G.CFace d (G.fb2 d) := by
    have := G.cface_face d; rwa [h.face_d hp] at this
  have ea1d : G.CFace (G.edge (G.fa1 d)) d := by
    have := G.cface_face (G.edge (G.fa1 d)); rwa [face_edge_eq (z := G.fa1 d) (w := d) rfl] at this
  refine ⟨db2, ?_, ea1d.trans db2, ?_, ?_⟩
  · have := G.cface_face (G.edge (G.fb2 d))
    rwa [face_edge_eq (z := G.fb2 d) (w := G.fb1 d) rfl] at this
  · exact hbr.not_cface_node (G.fb1 d)
  · intro hc
    exact hbr.not_cface_node d ((db2.trans hc).symm)

/-- A contract path from the face of `b1` to the face of `a1` (the flipped ring
through `d`) closes, through `a1` and `b2`, into a contract ring of `G` that
avoids the flipped E-link. -/
theorem FlipOK.ring_of_path_d (h : G.FlipOK d) (hp : G.Plain) (hbr : G.Bridgeless)
    {cc t : List D} (hd : d ∉ G.insertE cc) (ha1 : G.fa1 d ∈ G.insertE cc)
    (hb2 : G.fb2 d ∉ G.insertE cc)
    (hP : G.ContractPath cc (G.fb1 d) (G.fa1 d) t) :
    ∃ q, G.ContractRing cc q ∧ d ∉ q ∧ G.edge d ∉ q := by
  have F := h.faces hp hbr
  obtain ⟨hne, hch, hin, hhd, hlast, hsim, hav⟩ := hP
  have hed : G.edge d ∉ G.insertE cc := fun hm => hd (by
    have := edge_mem_insertE' hp hm; rwa [hp.edge_edge] at this)
  have tnd : ∀ z ∈ t, z ≠ d := fun z hz e => hd (e ▸ hin z hz)
  have tned : ∀ z ∈ t, z ≠ G.edge d := fun z hz e => hed (e ▸ hin z hz)
  by_cases hX : ∃ z ∈ t, G.CFace d z
  · -- cut at the first visit of the face of d: ring b2 :: t1
    obtain ⟨z, hz, hdz⟩ := hX
    obtain ⟨t1, t2, rfl⟩ := List.append_of_mem hz
    have ht1 : t1 ≠ [] := by
      rintro rfl
      exact F.b2b1 ((F.db2.symm.trans hdz).trans (hhd z rfl).symm)
    rw [List.isChain_append] at hch
    rw [simple_append] at hsim
    refine ⟨G.fb2 d :: t1, ⟨⟨isCyclicChain_of_parts ht1 ?_ hch.1 ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro y hy
      have e : (t1 ++ z :: t2).head? = t1.head? := by
        rcases t1 with _ | ⟨u, t1⟩
        · exact absurd rfl ht1
        · rfl
      exact F.eb2.trans (hhd y (e ▸ hy))
    · intro y hy
      have := hch.2.2 y hy z rfl
      exact this.trans (hdz.symm.trans F.db2)
    · rw [simple_cons]
      refine ⟨fun ⟨y, hy, hc⟩ => ?_, hsim.1⟩
      have : G.CFace y z := (hc.symm.trans F.db2.symm).trans hdz
      exact hsim.2.2 y hy ⟨z, List.mem_cons_self, this⟩
    · rcases t1 with _ | ⟨y, _ | ⟨y', t1⟩⟩
      · exact absurd rfl ht1
      · show G.edge (G.fb2 d) ≠ y
        intro e
        apply hb2
        have := edge_mem_insertE' hp (hin y (by simp))
        rwa [← e, hp.edge_edge] at this
      · trivial
    · intro w hw; exact hin w (List.mem_append_left _ hw)
    · intro hm
      rcases List.mem_cons.mp hm with e | hm
      · exact h.h5 e
      · exact tnd d (by simp [hm]) rfl
    · intro hm
      rcases List.mem_cons.mp hm with e | hm
      · exact h.h14 (e.symm.trans rfl).symm
      · exact tned _ (by simp [hm]) rfl
  · push Not at hX
    have hbt : ∀ z ∈ t, ¬ G.CFace (G.fb2 d) z := fun z hz hc => hX z hz (F.db2.trans hc)
    refine ⟨G.fb2 d :: (t ++ [G.fa1 d]), ⟨⟨isCyclicChain_of_parts (by simp) ?_ ?_ ?_, ?_⟩, ?_, ?_⟩,
      ?_, ?_⟩
    · intro y hy
      rw [List.head?_append] at hy
      have hy' : y ∈ t.head? := by
        rcases t with _ | ⟨u, t⟩
        · exact absurd rfl hne
        · simpa using hy
      exact F.eb2.trans (hhd y hy')
    · rw [List.isChain_append]
      refine ⟨hch, List.isChain_singleton _, fun x hx y hy => ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact hlast x hx
    · intro y hy
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
        Option.mem_def, Option.some.injEq] at hy
      subst hy
      exact F.ea1
    · rw [simple_cons, simple_append]
      refine ⟨?_, hsim, by simp [Simple], ?_⟩
      · rintro ⟨y, hy, hc⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact hbt y hy hc
        · simp at hy; subst hy; exact F.b2a1 hc
      · intro x hx ⟨y, hy, hc⟩
        simp at hy; subst hy
        exact hav x hx hc.symm
    · have : 0 < t.length := List.length_pos_iff.mpr hne
      have hl3 : 2 < (G.fb2 d :: (t ++ [G.fa1 d])).length := by
        simp only [List.length_cons, List.length_append, List.length_singleton]; omega
      exact G.properRing_of_two_lt_length hl3
    · intro w hw
      have hw' : w ∈ t ++ [G.fa1 d] := hw
      rcases List.mem_append.mp hw' with hw | hw
      · exact hin w hw
      · rw [List.mem_singleton] at hw; subst hw; exact ha1
    · intro hm
      rcases List.mem_cons.mp hm with e | hm
      · exact h.h5 e
      · rcases List.mem_append.mp hm with hm | hm
        · exact tnd d hm rfl
        · simp at hm; exact h.h1 hm
    · intro hm
      rcases List.mem_cons.mp hm with e | hm
      · exact h.h14 e
      · rcases List.mem_append.mp hm with hm | hm
        · exact tned _ hm rfl
        · simp at hm; exact h.h7 hm.symm

/-- The mirror case: a contract path from the face of `a1` to the face of `b1`
(the flipped ring through `edge d`) closes, through `edge b2` (and `edge a1`), into
a contract ring of `G` that avoids the flipped E-link. -/
theorem FlipOK.ring_of_path_ed (h : G.FlipOK d) (hp : G.Plain) (hbr : G.Bridgeless)
    {cc t : List D} (hd : d ∉ G.insertE cc) (ha1 : G.fa1 d ∈ G.insertE cc)
    (hb2 : G.fb2 d ∉ G.insertE cc)
    (hP : G.ContractPath cc (G.fa1 d) (G.fb1 d) t) :
    ∃ q, G.ContractRing cc q ∧ d ∉ q ∧ G.edge d ∉ q := by
  have F := h.faces hp hbr
  obtain ⟨hne, hch, hin, hhd, hlast, hsim, hav⟩ := hP
  have hed : G.edge d ∉ G.insertE cc := fun hm => hd (by
    have := edge_mem_insertE' hp hm; rwa [hp.edge_edge] at this)
  have tnd : ∀ z ∈ t, z ≠ d := fun z hz e => hd (e ▸ hin z hz)
  have tned : ∀ z ∈ t, z ≠ G.edge d := fun z hz e => hed (e ▸ hin z hz)
  have eb2d : G.edge (G.fb2 d) ≠ d := fun e => h.h14 (by
    have := congrArg G.edge e; rw [hp.edge_edge] at this; exact this.symm)
  have eb2ed : G.edge (G.fb2 d) ≠ G.edge d := fun e => h.h5 (G.edge.injective e).symm
  have hlast' : ∀ y ∈ t.getLast?, G.Rlink y (G.edge (G.fb2 d)) :=
    fun y hy => (hlast y hy).trans F.eb2.symm
  have hB : ∀ y ∈ t, ¬ G.CFace (G.edge (G.fb2 d)) y := fun y hy hc => hav y hy (F.eb2.symm.trans hc)
  by_cases hX : ∃ z ∈ t, G.CFace d z
  · obtain ⟨z, hz, hdz⟩ := hX
    obtain ⟨t1, t2, rfl⟩ := List.append_of_mem hz
    rw [List.isChain_append] at hch
    rw [simple_append] at hsim
    have hl2 : ∀ y ∈ (z :: t2).getLast?, G.Rlink y (G.edge (G.fb2 d)) := by
      intro y hy
      refine hlast' y ?_
      rw [List.getLast?_append]; simp only [List.getLast?_cons] at hy ⊢; simp [hy]
    refine ⟨G.edge (G.fb2 d) :: z :: t2,
      ⟨⟨isCyclicChain_of_parts (List.cons_ne_nil _ _) ?_ hch.2.1 hl2, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      show G.CFace (G.edge (G.edge (G.fb2 d))) z
      rw [hp.edge_edge]; exact F.db2.symm.trans hdz
    · rw [simple_cons]
      exact ⟨fun ⟨y, hy, hc⟩ => hB y (List.mem_append_right _ hy) hc, hsim.2.1⟩
    · rcases t2 with _ | ⟨u, t2⟩
      · show G.edge (G.edge (G.fb2 d)) ≠ z
        rw [hp.edge_edge]
        exact fun e => hb2 (e ▸ hin z (by simp))
      · trivial
    · intro w hw; exact hin w (List.mem_append_right _ hw)
    · intro hm
      rcases List.mem_cons.mp hm with e | hm
      · exact eb2d e.symm
      · exact tnd d (List.mem_append_right _ hm) rfl
    · intro hm
      rcases List.mem_cons.mp hm with e | hm
      · exact eb2ed e.symm
      · exact tned _ (List.mem_append_right _ hm) rfl
  · push Not at hX
    obtain ⟨u, t', rfl⟩ : ∃ u t', t = u :: t' := by
      rcases t with _ | ⟨u, t'⟩
      · exact absurd rfl hne
      · exact ⟨u, t', rfl⟩
    refine ⟨G.edge (G.fb2 d) :: G.edge (G.fa1 d) :: u :: t',
      ⟨⟨isCyclicChain_of_parts (List.cons_ne_nil _ _) ?_ ?_ ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · intro y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      change G.CFace (G.edge (G.edge (G.fb2 d))) (G.edge (G.fa1 d))
      rw [hp.edge_edge]; exact F.ea1.symm
    · refine List.isChain_cons_cons.mpr ⟨?_, hch⟩
      change G.CFace (G.edge (G.edge (G.fa1 d))) u
      rw [hp.edge_edge]; exact hhd u rfl
    · intro y hy
      refine hlast' y ?_
      rw [List.getLast?_cons_cons] at hy; exact hy
    · rw [simple_cons, simple_cons]
      refine ⟨?_, ?_, hsim⟩
      · rintro ⟨y, hy, hc⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hbr (G.fb2 d) (hc.trans F.ea1).symm
        · exact hB y hy hc
      · rintro ⟨y, hy, hc⟩
        exact hX y hy (F.db2.trans (F.ea1.symm.trans hc))
    · trivial
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact edge_mem_insertE' hp ha1
      · exact hin w hw
    · intro hm
      rcases List.mem_cons.mp hm with e | hm
      · exact eb2d e.symm
      rcases List.mem_cons.mp hm with e | hm
      · exact h.h7 (by have := congrArg G.edge e; rw [hp.edge_edge] at this; exact this.symm)
      · exact tnd d hm rfl
    · intro hm
      rcases List.mem_cons.mp hm with e | hm
      · exact eb2ed e.symm
      rcases List.mem_cons.mp hm with e | hm
      · exact h.h1 (G.edge.injective e)
      · exact tned _ hm rfl

/-- **No contract ring after the flip**, from one statement about `G`: every
contract ring of `cc` in `G` runs through the flipped E-link (`hG`).  The rings
of the flipped map through the new E-link are closed up in `G` through `a1`
(contracted) and `b2` (not contracted). -/
theorem FlipOK.noContractRing_flip' [Fintype D] (h : G.FlipOK d) (hp : G.Plain)
    (hbr : G.Bridgeless) {cc : List D} (hd : d ∉ G.insertE cc)
    (ha1 : G.fa1 d ∈ G.insertE cc) (hb2 : G.fb2 d ∉ G.insertE cc)
    (hG : ∀ q, G.ContractRing cc q → d ∈ q ∨ G.fed d ∈ q) :
    ∀ q, ¬ (G.flip d).ContractRing cc q := by
  refine h.noContractRing_flip hp hd hG (fun t hP => ?_) (fun t hP => ?_)
  · obtain ⟨q, hq, h1, h2⟩ := h.ring_of_path_d hp hbr hd ha1 hb2 hP
    rcases hG q hq with e | e
    · exact h1 e
    · exact h2 e
  · obtain ⟨q, hq, h1, h2⟩ := h.ring_of_path_ed hp hbr hd ha1 hb2 hP
    rcases hG q hq with e | e
    · exact h1 e
    · exact h2 e

end FourColor.Hypermap

#print axioms FourColor.Hypermap.contractRing_avoid
#print axioms FourColor.Hypermap.FlipOK.noContractRing_flip'

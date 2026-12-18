import FourColorGeometry.Flip.FlipEdge
import FourColor.Coloring
import FourColor.Contract

set_option autoImplicit false

/-!
# Colorings of a flipped map, read back on the original map

General tool (any plain hypermap, any flippable dart `d`, see `FlipOK`).

`G.flip d` has the same darts and the same `edge` as `G`; only the two faces
on either side of the flipped edge change.  A contract coloring `k` of
`G.flip d` becomes a coloring `unflipCol k` of `G` by giving the two darts
`d`, `edge d` the colors of their old face neighbours (`fb2`, `fa2`).

`ccColoring_unflip`: if `k` is a contract coloring of `G.flip d` for `cc`,
and `d` is not contracted, then `unflipCol k` is a contract coloring of `G`
for `d :: cc` (when the two old faces at the ends of `d` got equal colors) or
for `cc` (when they did not).  So a contraction done after the flip is, seen
from `G`, the same contraction plus the flipped E-link.
-/

namespace FourColor.Hypermap

open Equiv Equiv.Perm

variable {D : Type*} [DecidableEq D] {G : Hypermap D} {d : D}

/-- The coloring of `G` read off a coloring `k` of `G.flip d`. -/
def unflipCol (G : Hypermap D) (d : D) (k : D → Color) : D → Color := fun x =>
  if x = d then k (G.fb2 d) else if x = G.fed d then k (G.fa2 d) else k x

theorem unflipCol_d (k : D → Color) : unflipCol G d k d = k (G.fb2 d) := by
  simp [unflipCol]

theorem unflipCol_ed (h : G.FlipOK d) (k : D → Color) :
    unflipCol G d k (G.fed d) = k (G.fa2 d) := by
  simp [unflipCol, Ne.symm h.h3]

theorem unflipCol_other (k : D → Color) {x : D} (h0 : x ≠ d) (h1 : x ≠ G.fed d) :
    unflipCol G d k x = k x := by
  simp [unflipCol, h0, h1]

/-- `face (edge z) = node⁻¹ z`, in the form used below. -/
theorem face_edge_eq {z w : D} (hw : G.node w = z) : G.face (G.edge z) = w := by
  apply G.node.injective
  rw [edgeK, hw]

theorem FlipOK.face_d (h : G.FlipOK d) (hp : G.Plain) : G.face d = G.fb2 d := by
  have := face_edge_eq (G := G) (z := G.fed d) (w := G.fb2 d) h.n2
  simpa [fed, hp.edge_edge] using this

theorem FlipOK.face_ed (h : G.FlipOK d) : G.face (G.fed d) = G.fa2 d :=
  face_edge_eq (G := G) h.n1

theorem inv_apply_of {s : Perm D} {y z : D} (h : s z = y) : s⁻¹ y = z := by
  rw [Perm.inv_eq_iff_eq]; exact h.symm

theorem edge_eq_d_of_plain (hp : G.Plain) {w : D} (hw : G.edge w = d) : w = G.fed d :=
  calc w = G.edge (G.edge w) := (hp.edge_edge w).symm
    _ = G.fed d := by rw [hw]; rfl

theorem edge_eq_ed_of_plain (hp : G.Plain) {w : D} (hw : G.edge w = G.fed d) : w = d :=
  calc w = G.edge (G.edge w) := (hp.edge_edge w).symm
    _ = d := by rw [hw]; exact hp.edge_edge d

/-- Core of `unflip_face`, at `x = edge (node y)`. -/
theorem FlipOK.unflip_face_aux (h : G.FlipOK d) (hp : G.Plain) {k : D → Color}
    (hk : ∀ x, k ((G.flip d).face x) = k x) (y : D) :
    unflipCol G d k y = unflipCol G d k (G.edge (G.node y)) := by
  have key : k ((G.flipSigma d)⁻¹ y) = k (G.edge (G.node y)) := by
    have := hk (G.edge (G.node y)); rw [flip_face_apply, G.nodeK] at this; exact this
  have hHd : k (G.fa1 d) = k d := by
    rw [← hk d, flip_face_apply, h.face_d hp, inv_apply_of h.sig_a1]
  have hHed : k (G.fb1 d) = k (G.fed d) := by
    rw [← hk (G.fed d), flip_face_apply, h.face_ed, inv_apply_of h.sig_b1]
  -- `edge (node y)` avoids `d`, `edge d` unless `y` is `b2` or `a2`
  have off : ∀ z, z ≠ G.fb2 d → z ≠ G.fa2 d →
      unflipCol G d k (G.edge (G.node z)) = k (G.edge (G.node z)) := by
    intro z hz1 hz2
    apply unflipCol_other
    · intro he
      have := edge_eq_d_of_plain hp he
      apply hz1; apply G.node.injective; rw [this]; exact h.n2.symm
    · intro he
      have := edge_eq_ed_of_plain hp he
      apply hz2; apply G.node.injective; rw [this]; exact h.n1.symm
  by_cases hyd : y = d
  · subst y
    rw [unflipCol_d, off _ h.h5 h.h2, ← key, inv_apply_of h.sig_b2]
  by_cases hya1 : y = G.fa1 d
  · subst y
    rw [unflipCol_other _ (Ne.symm h.h1) h.h7, off _ h.h9 h.h6, ← key, inv_apply_of h.sig_d, hHd]
  by_cases hya2 : y = G.fa2 d
  · subst y
    rw [unflipCol_other _ (Ne.symm h.h2) h.h10, h.n1]; exact (unflipCol_ed h k).symm
  by_cases hyed : y = G.fed d
  · subst y
    rw [unflipCol_ed h, off _ h.h14 (Ne.symm h.h10), ← key, inv_apply_of h.sig_a2]
  by_cases hyb1 : y = G.fb1 d
  · subst y
    rw [unflipCol_other _ (Ne.symm h.h4) (Ne.symm h.h13), off _ h.h15 (Ne.symm h.h11), ← key,
      inv_apply_of h.sig_ed, hHed]
  by_cases hyb2 : y = G.fb2 d
  · subst y
    rw [unflipCol_other _ (Ne.symm h.h5) (Ne.symm h.h14), h.n2, fed, hp.edge_edge, unflipCol_d]
  · rw [unflipCol_other _ hyd hyed, off _ hyb2 hya2, ← key, inv_apply_of (h.sig_other hyd hya1 hya2 hyed hyb1 hyb2)]

/-- **The read-back coloring is constant on the faces of `G`.** -/
theorem FlipOK.unflip_face (h : G.FlipOK d) (hp : G.Plain) {k : D → Color}
    (hk : ∀ x, k ((G.flip d).face x) = k x) (x : D) :
    unflipCol G d k (G.face x) = unflipCol G d k x := by
  have := h.unflip_face_aux hp hk (G.face x)
  rwa [G.faceK] at this

omit [DecidableEq D] in
theorem insertE_flip [DecidableEq D] (p : List D) : (G.flip d).insertE p = G.insertE p := by
  induction p with
  | nil => rfl
  | cons x p ih => simp [ih]

omit [DecidableEq D] in
/-- The edge closure is closed under `edge` (plain maps; no finiteness needed). -/
theorem edge_mem_insertE' (hp : G.Plain) {p : List D} {x : D} (hx : x ∈ G.insertE p) :
    G.edge x ∈ G.insertE p := by
  induction p with
  | nil => simp at hx
  | cons y p ih =>
    simp only [insertE_cons, List.mem_cons] at hx ⊢
    rcases hx with rfl | rfl | hx
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (hp.edge_edge y)
    · exact Or.inr (Or.inr (ih hx))

/-- **A contract coloring of the flipped map is a contract coloring of `G`**,
for `d :: cc` when the two faces that `d` used to separate get equal colors,
and for `cc` otherwise.  The flipped E-link `d` must not be contracted. -/
theorem FlipOK.ccColoring_unflip (h : G.FlipOK d) (hp : G.Plain) {cc : List D}
    {k : D → Color} (hk : (G.flip d).CcColoring cc k) (hd : d ∉ G.insertE cc) :
    (k (G.fa2 d) = k (G.fb2 d) → G.CcColoring (d :: cc) (unflipCol G d k)) ∧
    (k (G.fa2 d) ≠ k (G.fb2 d) → G.CcColoring cc (unflipCol G d k)) := by
  have hed : G.fed d ∉ G.insertE cc := fun hm => hd (by
    have := edge_mem_insertE' hp hm; rwa [fed, hp.edge_edge] at this)
  have hface := h.unflip_face hp hk.face
  have hedge_d : G.edge d = G.fed d := rfl
  have hedge_ed : G.edge (G.fed d) = d := hp.edge_edge d
  -- off the flipped E-link nothing changes
  have hoff : ∀ x, x ≠ d → x ≠ G.fed d →
      (unflipCol G d k (G.edge x) = unflipCol G d k x ↔ x ∈ G.insertE cc) := by
    intro x x0 x1
    have e0 : G.edge x ≠ d := fun e => x1 (edge_eq_d_of_plain hp e)
    have e1 : G.edge x ≠ G.fed d := fun e => x0 (edge_eq_ed_of_plain hp e)
    rw [unflipCol_other _ e0 e1, unflipCol_other _ x0 x1, ← insertE_flip (d := d)]
    exact hk.edge x
  constructor
  · intro heq
    refine ⟨?_, hface⟩
    intro x
    by_cases x0 : x = d
    · subst x0
      simp only [insertE_cons, List.mem_cons, true_or, iff_true]
      rw [hedge_d, unflipCol_ed h, unflipCol_d]; exact heq
    by_cases x1 : x = G.fed d
    · subst x1
      simp only [insertE_cons, List.mem_cons, hedge_d, true_or, or_true, iff_true]
      rw [hedge_ed, unflipCol_ed h, unflipCol_d]; exact heq.symm
    rw [hoff x x0 x1]
    simp only [insertE_cons, List.mem_cons, x0, hedge_d, x1, false_or]
  · intro hne
    refine ⟨?_, hface⟩
    intro x
    by_cases x0 : x = d
    · subst x0
      rw [hedge_d, unflipCol_ed h, unflipCol_d]
      exact ⟨fun e => absurd e hne, fun m => absurd m hd⟩
    by_cases x1 : x = G.fed d
    · subst x1
      rw [hedge_ed, unflipCol_ed h, unflipCol_d]
      exact ⟨fun e => absurd e.symm hne, fun m => absurd m hed⟩
    exact hoff x x0 x1

omit [DecidableEq D] in
private theorem cross_cnode {x y : D} (hx : G.CNode d x) (hy : G.CNode (G.edge d) y) (e : x = y) :
    G.CNode d (G.edge d) :=
  hx.trans (e ▸ hy).symm

/-- **Every dart of a cubic map without a loop at it is flippable.** -/
theorem flipOK_of_cubic (hc : G.Cubic) (hnc : ¬ G.CNode d (G.edge d)) : G.FlipOK d := by
  have n3 : ∀ x, G.node (G.node (G.node x)) = x := fun x => hc.node_node_node x
  have n0 : ∀ x, G.node x ≠ x := fun x => hc.node_ne x
  have n2 : ∀ x, G.node (G.node x) ≠ x := fun x e => n0 x (by
    have := congrArg G.node e; rw [n3] at this; exact this.symm)
  have c0 : ∀ x : D, G.CNode x x := fun x => Perm.SameCycle.refl _ _
  have c1 : ∀ x : D, G.CNode x (G.node x) := fun x => (c0 x).apply_right
  have c2 : ∀ x : D, G.CNode x (G.node (G.node x)) := fun x => (c1 x).apply_right
  refine ⟨n3 d, n3 (G.edge d), (n0 d).symm, (n2 d).symm, ?_, ?_, ?_, n0 (G.node d) |>.symm,
    ?_, ?_, ?_, ?_, ?_, ?_, (n0 (G.edge d)).symm, (n2 (G.edge d)).symm,
    (n0 (G.node (G.edge d))).symm⟩ <;>
  first
  | exact fun e => hnc (cross_cnode (c0 _) (c0 _) e)
  | exact fun e => hnc (cross_cnode (c0 _) (c1 _) e)
  | exact fun e => hnc (cross_cnode (c0 _) (c2 _) e)
  | exact fun e => hnc (cross_cnode (c1 _) (c0 _) e)
  | exact fun e => hnc (cross_cnode (c1 _) (c1 _) e)
  | exact fun e => hnc (cross_cnode (c1 _) (c2 _) e)
  | exact fun e => hnc (cross_cnode (c2 _) (c0 _) e)
  | exact fun e => hnc (cross_cnode (c2 _) (c1 _) e)
  | exact fun e => hnc (cross_cnode (c2 _) (c2 _) e)

omit [DecidableEq D] in
theorem isChain_imp_mem {R S : D → D → Prop} :
    ∀ (p : List D), (∀ x ∈ p, ∀ y ∈ p, R x y → S x y) → List.IsChain R p → List.IsChain S p
  | [], _, _ => List.IsChain.nil
  | [_], _, _ => List.IsChain.singleton _
  | x :: y :: t, hrs, h => by
    rw [List.isChain_cons_cons] at h ⊢
    exact ⟨hrs x (by simp) y (by simp) h.1,
      isChain_imp_mem (y :: t) (fun a ha b hb =>
        hrs a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)) h.2⟩

omit [DecidableEq D] in
theorem isCyclicChain_imp_mem {R S : D → D → Prop} {p : List D}
    (hrs : ∀ x ∈ p, ∀ y ∈ p, R x y → S x y) (h : IsCyclicChain R p) : IsCyclicChain S p :=
  ⟨isChain_imp_mem p hrs h.1, fun x hx y hy =>
    hrs x (List.mem_of_mem_getLast? hx) y (List.mem_of_mem_head? hy) (h.2 x hx y hy)⟩

omit [DecidableEq D] in
theorem properRing_flip [DecidableEq D] (q : List D) : (G.flip d).ProperRing q ↔ G.ProperRing q := by
  rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> exact Iff.rfl

/-- **Contract rings of the flipped map that avoid the flipped E-link are
contract rings of the original map** (same darts, same contract). -/
theorem FlipOK.contractRing_unflip [Fintype D] (h : G.FlipOK d) (hp : G.Plain) {cc q : List D}
    (hq : (G.flip d).ContractRing cc q) (hd : d ∉ q) (hed : G.fed d ∉ q) :
    G.ContractRing cc q := by
  have ne0 : ∀ x ∈ q, x ≠ d := fun x hx e => hd (e ▸ hx)
  have ne3 : ∀ x ∈ q, x ≠ G.fed d := fun x hx e => hed (e ▸ hx)
  have e0 : ∀ x ∈ q, G.edge x ≠ d := fun x hx e => ne3 x hx (edge_eq_d_of_plain hp e)
  have e3 : ∀ x ∈ q, G.edge x ≠ G.fed d := fun x hx e => ne0 x hx (edge_eq_ed_of_plain hp e)
  refine ⟨⟨?_, ?_⟩, (properRing_flip q).mp hq.proper, ?_⟩
  · refine isCyclicChain_imp_mem (fun x hx y hy hr => ?_) hq.scycle.1
    change (G.flip d).CFace (G.edge x) y at hr
    exact (h.cface_iff hp (e0 x hx) (e3 x hx) (ne0 y hy) (ne3 y hy)).mp hr
  · refine hq.scycle.2.imp_of_mem (fun {x y} hx hy hn hc => hn ?_)
    exact (h.cface_iff hp (ne0 x hx) (ne3 x hx) (ne0 y hy) (ne3 y hy)).mpr hc
  · intro z hz; rw [← insertE_flip (d := d)]; exact hq.tail_mem z hz

variable (G) in
/-- A *contract path* from the face of `a` to the face of `b`: a nonempty
`Rlink` chain of contracted darts starting in the face of `a` whose last dart's
E-link leads into the face of `b`. -/
def ContractPath (cc : List D) (a b : D) (t : List D) : Prop :=
  t ≠ [] ∧ List.IsChain G.Rlink t ∧ (∀ z ∈ t, z ∈ G.insertE cc) ∧
    (∀ x ∈ t.head?, G.CFace a x) ∧ (∀ x ∈ t.getLast?, G.CFace (G.edge x) b) ∧
    G.Simple t ∧ (∀ z ∈ t, ¬ G.CFace b z)

/-- A contract ring of the flipped map whose head is the flipped dart `x0`
(`d` or `edge d`) is a contract path of `G` from the new face of `edge x0` to
the new face of `x0`. -/
theorem FlipOK.contractPath_of_ring [Fintype D] (h : G.FlipOK d) (hp : G.Plain)
    {cc : List D} (hd : d ∉ G.insertE cc) {x0 a b : D} {t : List D}
    (ha : (G.flip d).face (G.edge x0) = a) (hb : (G.flip d).face x0 = b)
    (ha0 : a ≠ d) (ha3 : a ≠ G.fed d) (hb0 : b ≠ d) (hb3 : b ≠ G.fed d)
    (hq : (G.flip d).ContractRing cc (x0 :: t)) : G.ContractPath cc a b t := by
  have hed : G.fed d ∉ G.insertE cc := fun hm => hd (by
    have := edge_mem_insertE' hp hm; rwa [fed, hp.edge_edge] at this)
  have tin : ∀ z ∈ t, z ∈ G.insertE cc := fun z hz => by
    rw [← insertE_flip (d := d)]; exact hq.tail_mem z hz
  have ne0 : ∀ z ∈ t, z ≠ d := fun z hz e => hd (e ▸ tin z hz)
  have ne3 : ∀ z ∈ t, z ≠ G.fed d := fun z hz e => hed (e ▸ tin z hz)
  have e0 : ∀ z ∈ t, G.edge z ≠ d := fun z hz e => ne3 z hz (edge_eq_d_of_plain hp e)
  have e3 : ∀ z ∈ t, G.edge z ≠ G.fed d := fun z hz e => ne0 z hz (edge_eq_ed_of_plain hp e)
  rcases t with _ | ⟨y, t'⟩
  · exact absurd hq.proper (by simp [ProperRing])
  have hcyc := isCyclicChain_cons.mp hq.scycle.1
  rw [List.isChain_cons_cons] at hcyc
  obtain ⟨⟨hy, hch⟩, hlast⟩ := hcyc
  have hsimH := hq.scycle.2
  rw [simple_cons] at hsimH
  refine ⟨List.cons_ne_nil _ _, ?_, tin, ?_, ?_, ?_, ?_⟩
  · refine isChain_imp_mem _ (fun u hu v hv hr => ?_) hch
    change (G.flip d).CFace (G.edge u) v at hr
    exact (h.cface_iff hp (e0 u hu) (e3 u hu) (ne0 v hv) (ne3 v hv)).mp hr
  · intro x hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    subst hx
    change (G.flip d).face.SameCycle (G.edge x0) y at hy
    rw [← Perm.sameCycle_apply_left] at hy
    rw [ha] at hy
    exact (h.cface_iff hp ha0 ha3 (ne0 y (by simp)) (ne3 y (by simp))).mp hy
  · intro x hx
    have hxl : x = (y :: t').getLast (List.cons_ne_nil _ _) := by
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.mem_def,
        Option.some.injEq] at hx
      exact hx.symm
    have hxm : x ∈ y :: t' := hxl ▸ List.getLast_mem _
    rw [List.getLast_cons (List.cons_ne_nil _ _)] at hlast
    rw [← hxl] at hlast
    change (G.flip d).face.SameCycle (G.edge x) x0 at hlast
    rw [← Perm.sameCycle_apply_right] at hlast
    rw [hb] at hlast
    exact (h.cface_iff hp (e0 x hxm) (e3 x hxm) hb0 hb3).mp hlast
  · refine hsimH.2.imp_of_mem (fun {u v} hu hv hn hc => hn ?_)
    exact (h.cface_iff hp (ne0 u hu) (ne3 u hu) (ne0 v hv) (ne3 v hv)).mpr hc
  · intro z hz hc
    apply hsimH.1
    refine ⟨z, hz, ?_⟩
    have hc' := (h.cface_iff hp hb0 hb3 (ne0 z hz) (ne3 z hz)).mpr hc
    rw [← hb] at hc'
    exact (G.flip d).cface_face x0 |>.trans hc'

/-- **No contract ring after the flip**, reduced to two statements about `G`:
no contract ring of `G` for `cc` avoids the flipped E-link, and the contract
does not link the two faces that the new E-link joins (no contract path between
the faces of `fa1 d` and `fb1 d`, either way). -/
theorem FlipOK.noContractRing_flip [Fintype D] (h : G.FlipOK d) (hp : G.Plain) {cc : List D}
    (hd : d ∉ G.insertE cc)
    (hG : ∀ q, G.ContractRing cc q → d ∈ q ∨ G.fed d ∈ q)
    (hP1 : ∀ t, ¬ G.ContractPath cc (G.fb1 d) (G.fa1 d) t)
    (hP2 : ∀ t, ¬ G.ContractPath cc (G.fa1 d) (G.fb1 d) t) :
    ∀ q, ¬ (G.flip d).ContractRing cc q := by
  intro q hq
  have hed : G.fed d ∉ G.insertE cc := fun hm => hd (by
    have := edge_mem_insertE' hp hm; rwa [fed, hp.edge_edge] at this)
  have tin : ∀ z ∈ q.tail, z ∈ G.insertE cc := fun z hz => by
    rw [← insertE_flip (d := d)]; exact hq.tail_mem z hz
  have fd' : (G.flip d).face d = G.fa1 d := by
    rw [flip_face_apply, h.face_d hp, Perm.inv_eq_iff_eq, h.sig_a1]
  have fe' : (G.flip d).face (G.fed d) = G.fb1 d := by
    rw [flip_face_apply, h.face_ed, Perm.inv_eq_iff_eq, h.sig_b1]
  by_cases hin : d ∈ q ∨ G.fed d ∈ q
  · rcases q with _ | ⟨x0, t⟩
    · simp at hin
    have hx0 : x0 = d ∨ x0 = G.fed d := by
      rcases hin with hin | hin <;> rcases List.mem_cons.mp hin with e | e
      · exact Or.inl e.symm
      · exact absurd (tin d e) hd
      · exact Or.inr e.symm
      · exact absurd (tin _ e) hed
    rcases hx0 with rfl | rfl
    · exact hP1 t (h.contractPath_of_ring hp hd fe' fd' (Ne.symm h.h4) (Ne.symm h.h13)
        (Ne.symm h.h1) h.h7 hq)
    · have ha : (G.flip d).face (G.edge (G.fed d)) = G.fa1 d := by
        rw [fed, hp.edge_edge]; exact fd'
      exact hP2 t (h.contractPath_of_ring hp hd ha fe' (Ne.symm h.h1) h.h7
        (Ne.symm h.h4) (Ne.symm h.h13) hq)
  · push Not at hin
    rcases hG q (h.contractRing_unflip hp hq hin.1 hin.2) with e | e
    · exact hin.1 e
    · exact hin.2 e

omit [DecidableEq D] in
/-- **GENERAL TOOL: contracting two sides of a node contracts the third.**  In a
contract coloring, if two of the three E-links at a node of order three are
contracted, the coloring also gives equal colors across the third one, so it
must be contracted too. -/
theorem ccColoring_node_closed {cc : List D} {k : D → Color} (hk : G.CcColoring cc k) {x : D}
    (hn3 : G.node (G.node (G.node x)) = x)
    (h1 : G.node x ∈ G.insertE cc) (h2 : G.node (G.node x) ∈ G.insertE cc) :
    x ∈ G.insertE cc := by
  have f1 : k (G.edge (G.node x)) = k x := by rw [← hk.face, G.nodeK]
  have f2 : k (G.edge (G.node (G.node x))) = k (G.node x) := by rw [← hk.face, G.nodeK]
  have f3 : k (G.edge x) = k (G.node (G.node x)) := by
    have := G.nodeK (G.node (G.node x)); rw [hn3] at this
    rw [← hk.face, this]
  have e1 := (hk.edge _).mpr h1
  have e2 := (hk.edge _).mpr h2
  exact (hk.edge x).mp (by rw [f3, ← e2, f2, ← e1, f1])

end FourColor.Hypermap

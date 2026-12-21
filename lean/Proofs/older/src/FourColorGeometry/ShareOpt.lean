import FourColorGeometry.PlusCount

/-!
# The share rule with certified options

A `+1` face lists as options only the adjacent faces it SENDS TO in a donor pattern of `Ds`
(`sendsTo`): some dart `y` of the face fits a donor exactly and the edge at `face² y` leads into the option.
An option must have negative charge. This matches the search-level safe test (`dyn_safe.py`): the load of a
receiver counts only senders whose donor patterns point at it. Main results:

* `false_of_safe_opt`: charges `≤ 1` + every `+1` face has a negative option `r` whose load is at most its
  deficit ⇒ contradiction;
* `load_card_le`: the load of `r` is at most the number of converse fits of `Ds` around `r`;
* `false_of_recv_opt`: charges `≤ 1` + for every `+1` face a donor fit whose receiver passes the receiver bound
  ⇒ contradiction. Hypotheses are exactly what slack-1 presentations, box leaves and receiver hubcaps certify.
-/

namespace FourColor.Hypermap

open FourColor FourColor.L.Hypermap Finset

variable {D : Type*} [Finite D] (G : Hypermap D)

/-- `s` sends to `r` through a donor of `Ds` -/
def SendsTo (Ds : List Part) (s r : G.Face) : Prop :=
  ∃ y : D, Quotient.mk _ y = s ∧ Quotient.mk _ (G.edge (G.face (G.face y))) = r ∧ ∃ d ∈ Ds, G.ExactFitp y d

variable [Fintype G.Face] [DecidableEq G.Face]

open Classical in
/-- the load of `r`: `+1` faces sending to it -/
noncomputable def load1 (Ds : List Part) (r : G.Face) : Finset G.Face :=
  univ.filter fun s => G.fscore s = 1 ∧ G.SendsTo Ds s r

open Classical in
noncomputable def sendOpts (Ds : List Part) (q : G.Face) : Finset G.Face :=
  univ.filter fun r => G.SendsTo Ds q r ∧ G.fscore r < 0

variable {G}

theorem false_of_safe_opt (hG : G.PlanarPlainCubicConnected) (Ds : List Part)
    (hone : ∀ q, G.fscore q ≤ 1)
    (hsafe : ∀ q, G.fscore q = 1 → ∃ r, G.SendsTo Ds q r ∧ G.fscore r < 0 ∧
      ((G.load1 Ds r).card : ℤ) ≤ - G.fscore r) : False := by
  classical
  refine G.false_of_hall hG (G.sendOpts Ds) (fun q hq => le_antisymm (hone q) hq)
    (fun q _ r hr => by simp only [sendOpts, mem_filter] at hr; exact hr.2.2) ?_
  apply hall_of_safe
  intro s hs
  simp only [mem_filter, mem_univ, true_and] at hs
  obtain ⟨r, hst, hneg, hcard⟩ := hsafe s (le_antisymm (hone s) hs)
  refine ⟨r, by simp [sendOpts, hst, hneg], ?_⟩
  have hsub : ((univ.filter fun q => 0 < G.fscore q).filter fun s' => r ∈ G.sendOpts Ds s') ⊆ G.load1 Ds r := by
    intro s' h; simp only [mem_filter, mem_univ, true_and, sendOpts, load1] at h ⊢
    exact ⟨le_antisymm (hone s') h.1, h.2.1⟩
  refine le_trans (card_le_card hsub) ?_
  unfold deficit; simp only [zero_sub]; omega

theorem load_card_le {conv : Part → PRange × Part}
    (hplain : G.Plain) (hconv : G.ConverseSpec conv) (Ds : List Part) (x : D) :
    ((G.load1 Ds (Quotient.mk _ x)).card : ℤ) ≤
      ((orbitList G.face x).map fun z => (G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z : ℤ)).sum := by
  classical
  let snd : D → D := fun z => G.invFace2 (G.edge (G.face (G.face z)))
  let Z : Finset D := (orbitList G.face x).toFinset
  have hex : ∀ s ∈ G.load1 Ds (Quotient.mk _ x), ∃ z ∈ Z, Quotient.mk _ (snd z) = s ∧
      1 ≤ dcount (G.ExactFitp (snd z)) Ds := by
    intro s hs
    simp only [load1, mem_filter, mem_univ, true_and] at hs
    obtain ⟨-, y, hy, hyr, d, hd, hfit⟩ := hs
    have hsz : snd (G.invFace2 (G.edge (G.face (G.face y)))) = y := by
      simp only [snd, G.face_face_invFace2, hplain.edge_edge, G.invFace2_face_face]
    refine ⟨G.invFace2 (G.edge (G.face (G.face y))), ?_, by rw [hsz, hy], ?_⟩
    · have hxr : G.CFace x (G.edge (G.face (G.face y))) := (Quotient.exact hyr).symm
      have hc : G.CFace (G.edge (G.face (G.face y))) (G.invFace2 (G.edge (G.face (G.face y)))) := by
        have := G.cface_face (G.invFace2 (G.edge (G.face (G.face y))))
        have h2 := G.cface_face (G.face (G.invFace2 (G.edge (G.face (G.face y)))))
        rw [G.face_face_invFace2] at h2
        exact (this.trans h2).symm
      simp only [Z, List.mem_toFinset, mem_orbitList]
      exact hxr.trans hc
    · rw [hsz]; unfold dcount
      exact List.countP_pos_iff.2 ⟨d, hd, by simpa using hfit⟩
  haveI : Nonempty D := ⟨x⟩
  choose! g hgZ hgs hgc using hex
  have hinj : Set.InjOn g ((G.load1 Ds (Quotient.mk _ x) : Finset G.Face) : Set G.Face) := by
    intro s hs s' hs' he
    have := hgs s hs; have := hgs s' hs'
    simp_all
  have himg : (G.load1 Ds (Quotient.mk _ x)).image g ⊆ Z.filter fun z => 1 ≤ dcount (G.ExactFitp (snd z)) Ds := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    exact mem_filter.2 ⟨hgZ s hs, hgc s hs⟩
  have hcard := card_le_card himg
  rw [card_image_of_injOn hinj] at hcard
  have hone : ∀ z ∈ Z, (if 1 ≤ dcount (G.ExactFitp (snd z)) Ds then (1 : ℤ) else 0)
      ≤ (G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z : ℤ) := by
    intro z hz
    split_ifs with h
    · have hzx : G.arity z = G.arity x := by
        simp only [Z, List.mem_toFinset, mem_orbitList] at hz
        exact (G.arity_cface hz).symm
      have hle := dcount_le_dbound1_target hplain hconv hzx Ds
      have : (1 : ℕ) ≤ G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z := le_trans h hle
      exact_mod_cast this
    · exact_mod_cast Nat.zero_le _
  calc ((G.load1 Ds (Quotient.mk _ x)).card : ℤ)
      ≤ ((Z.filter fun z => 1 ≤ dcount (G.ExactFitp (snd z)) Ds).card : ℤ) := by exact_mod_cast hcard
    _ = ∑ z ∈ Z, (if 1 ≤ dcount (G.ExactFitp (snd z)) Ds then (1 : ℤ) else 0) := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
    _ ≤ ∑ z ∈ Z, (G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z : ℤ) := sum_le_sum hone
    _ = _ := by rw [List.sum_toFinset _ (nodup_orbitList _ _)]

/-- **Native share rule, certificate form.** Every face `≤ 1`; every `+1` face has a dart `y` fitting a donor of
`Ds` whose receiver dart `x` passes the receiver bound. Then no planar plain cubic connected map exists. -/
theorem false_of_recv_opt {conv : Part → PRange × Part} (hG : G.PlanarPlainCubicConnected)
    (hconv : G.ConverseSpec conv) (Ds : List Part)
    (hone : ∀ q, G.fscore q ≤ 1)
    (hrecv : ∀ y : D, G.dscore y = 1 → ∃ y' : D, G.CFace y y' ∧ (∃ d ∈ Ds, G.ExactFitp y' d) ∧
      let x := G.invFace2 (G.edge (G.face (G.face y')))
      G.dscore x + ((orbitList G.face x).map fun z =>
        (G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z : ℤ)).sum ≤ 0) : False := by
  classical
  have hplain : G.Plain := hG.1.1.1
  refine false_of_safe_opt hG Ds hone ?_
  intro q hq
  induction q using Quotient.inductionOn with
  | h y =>
  obtain ⟨y', hyy, ⟨d, hd, hfit⟩, hb⟩ := hrecv y (by simpa using hq)
  set x := G.invFace2 (G.edge (G.face (G.face y'))) with hx
  have hrx : Quotient.mk (Equiv.Perm.SameCycle.setoid G.face) (G.edge (G.face (G.face y'))) = Quotient.mk _ x := by
    apply Quotient.sound
    have := G.cface_face x
    have h2 := G.cface_face (G.face x)
    rw [hx, G.face_face_invFace2] at h2
    rw [hx] at this ⊢
    exact (this.trans h2).symm
  have hsend : G.SendsTo Ds (Quotient.mk _ y) (Quotient.mk _ x) :=
    ⟨y', Quotient.sound hyy.symm, hrx, d, hd, hfit⟩
  have hc := load_card_le hplain hconv Ds x
  have hmem : Quotient.mk _ y ∈ G.load1 Ds (Quotient.mk _ x) := by
    simp only [load1, mem_filter, mem_univ, true_and]; exact ⟨hq, hsend⟩
  have h1 : (1 : ℤ) ≤ (G.load1 Ds (Quotient.mk _ x)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨_, hmem⟩
  refine ⟨Quotient.mk _ x, hsend, ?_, ?_⟩ <;> simp only [fscore_mk] <;> omega

end FourColor.Hypermap

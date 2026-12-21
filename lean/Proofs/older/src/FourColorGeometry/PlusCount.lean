import FourColorGeometry.ReceiverCap
import FourColorGeometry.LocalSafe

/-!
# Counting the `+1` neighbours of a receiver by donor fits

If every dart of a `+1` face fits some donor pattern of `Ds` exactly (box completeness, all rotations), then
the number of `+1` faces adjacent to a face `r` is at most the number of converse fits of `Ds` around `r`.
With `recv_le_of_hubcap` this gives the safe-receiver condition of `false_of_local_safe` from a hubcap check.
-/

namespace FourColor.L.Hypermap

open FourColor FourColor.Hypermap Finset

variable {D : Type*} [Finite D] {G : Hypermap D}

theorem plusNbrs_card_le [Fintype G.Face] [DecidableEq G.Face] {conv : Part → PRange × Part}
    (hplain : G.Plain) (hconv : G.ConverseSpec conv) (Ds : List Part)
    (hbox : ∀ y, G.dscore y = 1 → ∃ d ∈ Ds, G.ExactFitp y d) (x : D) :
    ((G.plusNbrs (Quotient.mk _ x)).card : ℤ) ≤
      ((orbitList G.face x).map fun z => (G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z : ℤ)).sum := by
  classical
  -- the sender dart across the edge at `face² z`
  let snd : D → D := fun z => G.invFace2 (G.edge (G.face (G.face z)))
  let Z : Finset D := (orbitList G.face x).toFinset
  -- each `+1` neighbour is seen through some dart of `r`
  have hex : ∀ s ∈ G.plusNbrs (Quotient.mk _ x), ∃ z ∈ Z, Quotient.mk _ (snd z) = s := by
    intro s hs
    simp only [plusNbrs, mem_filter, mem_univ, true_and] at hs
    obtain ⟨⟨u, hu, hur⟩, -⟩ := hs
    refine ⟨G.invFace2 (G.edge u), ?_, ?_⟩
    · have hxr : G.CFace x (G.edge u) := (Quotient.exact hur).symm
      have hc : G.CFace (G.edge u) (G.invFace2 (G.edge u)) := by
        have := G.cface_face (G.invFace2 (G.edge u))
        have h2 := G.cface_face (G.face (G.invFace2 (G.edge u)))
        rw [G.face_face_invFace2] at h2
        exact (this.trans h2).symm
      simp only [Z, List.mem_toFinset, mem_orbitList]
      exact hxr.trans hc
    · simp only [snd, G.face_face_invFace2, hplain.edge_edge]
      rw [← hu]
      apply Quotient.sound
      have := G.cface_face (G.invFace2 u)
      have h2 := G.cface_face (G.face (G.invFace2 u))
      rw [G.face_face_invFace2] at h2
      exact this.trans h2
  haveI : Nonempty D := ⟨x⟩
  choose! g hgZ hgs using hex
  have hinj : Set.InjOn g ((G.plusNbrs (Quotient.mk _ x) : Finset G.Face) : Set G.Face) := by
    intro s hs s' hs' he
    have := hgs s hs; have := hgs s' hs'
    simp_all
  -- the image lies in the darts whose sender face is `+1`
  have himg : (G.plusNbrs (Quotient.mk _ x)).image g ⊆ Z.filter fun z => G.dscore (snd z) = 1 := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hz
    refine mem_filter.2 ⟨hgZ s hs, ?_⟩
    have h1 : G.fscore s = 1 := by
      simp only [plusNbrs, mem_filter, mem_univ, true_and] at hs; exact hs.2
    rw [← hgs s hs] at h1; simpa using h1
  have hcard := card_le_card himg
  rw [card_image_of_injOn hinj] at hcard
  -- each such dart carries at least one converse fit
  have hone : ∀ z ∈ Z, (if G.dscore (snd z) = 1 then (1 : ℤ) else 0)
      ≤ (G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z : ℤ) := by
    intro z hz
    split_ifs with h
    · obtain ⟨d, hd, hfit⟩ := hbox _ h
      have hzx : G.arity z = G.arity x := by
        simp only [Z, List.mem_toFinset, mem_orbitList] at hz
        exact (G.arity_cface hz).symm
      have hle := dcount_le_dbound1_target hplain hconv hzx Ds
      have hpos : 1 ≤ dcount (G.ExactFitp (snd z)) Ds := by
        unfold dcount
        exact List.countP_pos_iff.2 ⟨d, hd, by simpa using hfit⟩
      have : (1 : ℕ) ≤ G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z := le_trans hpos hle
      exact_mod_cast this
    · exact_mod_cast Nat.zero_le _
  calc ((G.plusNbrs (Quotient.mk _ x)).card : ℤ)
      ≤ ((Z.filter fun z => G.dscore (snd z) = 1).card : ℤ) := by exact_mod_cast hcard
    _ = ∑ z ∈ Z, (if G.dscore (snd z) = 1 then (1 : ℤ) else 0) := by
        rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_one]
    _ ≤ ∑ z ∈ Z, (G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z : ℤ) := sum_le_sum hone
    _ = _ := by
        rw [List.sum_toFinset _ (nodup_orbitList _ _)]

/-- **Safe receivers from receiver checks.** If every dart of a `+1` face fits a donor of `Ds`, and every `+1`
face has an adjacent face `r` at some dart `x` of which the receiver bound
`dscore x + Σ converse fits ≤ 0` holds, then the safe-receiver hypothesis of `false_of_local_safe` holds. -/
theorem safe_of_recv [Fintype G.Face] [DecidableEq G.Face] {conv : Part → PRange × Part}
    (hplain : G.Plain) (hconv : G.ConverseSpec conv) (Ds : List Part)
    (hbox : ∀ y, G.dscore y = 1 → ∃ d ∈ Ds, G.ExactFitp y d)
    (hrecv : ∀ q, G.fscore q = 1 → ∃ x : D, G.FAdj q (Quotient.mk _ x) ∧
      G.dscore x + ((orbitList G.face x).map fun z =>
        (G.dbound1 (pickTargetDrules conv (G.arity x) Ds) z : ℤ)).sum ≤ 0) :
    ∀ q, G.fscore q = 1 → ∃ r, G.FAdj q r ∧ G.fscore r < 0 ∧
      ((G.plusNbrs r).card : ℤ) ≤ - G.fscore r := by
  classical
  intro q hq
  obtain ⟨x, hadj, hb⟩ := hrecv q hq
  have hc := plusNbrs_card_le hplain hconv Ds hbox x
  have hmem : q ∈ G.plusNbrs (Quotient.mk _ x) := by
    simp [plusNbrs, hadj, hq]
  have h1 : (1 : ℤ) ≤ (G.plusNbrs (Quotient.mk _ x)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨q, hmem⟩
  refine ⟨Quotient.mk _ x, hadj, ?_, ?_⟩ <;> simp only [fscore_mk] <;> omega

end FourColor.L.Hypermap

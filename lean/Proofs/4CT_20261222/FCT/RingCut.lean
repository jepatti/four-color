module

public import FCT.Jordan

@[expose] public section

/-!
# A short ring of faces gives a Birkhoff cut

For a ring of `k` distinct faces with edges `x_i` from `F_i` to `F_{i+1}`, the side
`ringSide G x k` of `x 0` after cutting the ring edges (see `FCT.Jordan`) is `n`-closed, its cut darts
are exactly the `x_i`, and they form one hub node of `G.shrink (Outer K)` in the order
`x 0, x (k-1), …, x 1`. So `cut_le3`/`cut_eq4` apply: with a whole face on each side and `k ≤ 4`,
the map is colorable (given face-minimality).
-/

set_option linter.unusedSectionVars false

namespace FCT.Map

open Equiv Function Relation

universe u

variable {D : Type u} [DecidableEq D] [Finite D] {G : Map D} {x : ℕ → D}

/-- The side of `x 0` once the ring edges `x 0, …, x (k-1)` are cut. -/
def ringSide (G : Map D) (x : ℕ → D) (k : ℕ) : D → Prop := fun w => (cutF G x k).Conn w (x 0)

theorem succ_mod_inj {k l i : ℕ} (hl : l < k) (hi : i < k) (h : (l + 1) % k = (i + 1) % k) :
    l = i := by
  rcases Nat.lt_or_eq_of_le (show l + 1 ≤ k by omega) with h1 | h1 <;>
  rcases Nat.lt_or_eq_of_le (show i + 1 ≤ k by omega) with h2 | h2
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
  · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at h; omega
  · rw [Nat.mod_eq_of_lt h2, h1, Nat.mod_self] at h; omega
  · omega

section Side

variable (hp : G.Plain) {k : ℕ} (hk2 : 2 ≤ k)
  (hX : ∀ i j, i < k → j < k → (x i = x j ∨ x i = G.e (x j)) → i = j)
  (hF : ∀ i j, i < k → j < k → G.f.SameCycle (x i) (x j) → i = j)
  (hR : ∀ i, i < k → G.f.SameCycle (G.e (x i)) (x ((i + 1) % k)))
  (hP : G.Planar)

include hF hR in
/-- The marked darts on the face of `x ((i+1) % k)` are that dart and `e (x i)`. -/
theorem bad_face' {i : ℕ} (hi : i < k) {w : D} (hw : G.InX x k w)
    (hs : G.f.SameCycle (x ((i + 1) % k)) w) : w = x ((i + 1) % k) ∨ w = G.e (x i) := by
  have hk : 0 < k := by omega
  obtain ⟨l, hl, h | h⟩ := hw
  · subst h; left; rw [hF _ l (Nat.mod_lt _ hk) hl hs]
  · subst h; right
    have := hF _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) (hs.trans (hR l hl))
    rw [succ_mod_inj hl hi this.symm]

theorem side_nclosed : G.NClosed (ringSide G x k) := by
  intro z
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have : (cutF G x k).Conn z (G.n z) := by
    rw [← cutF_n (x := x) k]; exact EqvGen.rel _ _ (Or.inr (Or.inl rfl))
  exact ⟨fun h => hS.trans this h, fun h => hS.trans (hS.symm this) h⟩

include hp hX hF hR in
theorem side_x {i : ℕ} (hi : i < k) : ringSide G x k (x i) :=
  (EqvGen.is_equivalence _).symm (conn_x0 hp hX hF hR hi).1

include hp hk2 hX hF hR hP in
theorem side_ex {i : ℕ} (hi : i < k) : ¬ ringSide G x k (G.e (x i)) := by
  intro h
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  exact ring_separates hp hk2 hX hF hR hP
    (hS.symm (hS.trans (conn_x0 hp hX hF hR hi).2 h))

include hp hX in
theorem side_e {w : D} (hw : ¬ G.InX x k w) : ringSide G x k (G.e w) ↔ ringSide G x k w := by
  classical
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have : (cutF G x k).Conn w (G.e w) := by
    have h := cutF_e hp hX k le_rfl w; rw [ite_eq_right hw] at h
    rw [← h]; exact EqvGen.rel _ _ (Or.inl rfl)
  exact ⟨fun h => hS.trans this h, fun h => hS.trans (hS.symm this) h⟩

include hp hk2 hX hF hR hP in
theorem side_cut_iff (s : D) : G.CutK (ringSide G x k) s ↔ ∃ m < k, s = x m := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hs : G.InX x k s
    · obtain ⟨l, hl, h | h⟩ := hs
      · exact ⟨l, hl, h⟩
      · subst h; exact absurd h1 (side_ex hp hk2 hX hF hR hP hl)
    · exact absurd ((side_e hp hX hs).2 h1) h2
  · rintro ⟨m, hm, rfl⟩
    exact ⟨side_x hp hX hF hR hm, side_ex hp hk2 hX hF hR hP hm⟩

include hp hk2 hX hF hR hP in
theorem outer_x {m : ℕ} (hm : m < k) : G.Outer (ringSide G x k) (x m) :=
  fun h => side_ex hp hk2 hX hF hR hP hm h.2

include hp hk2 hX hF hR hP in
/-- Walking from `e (x i)` along its face, the first dart outside the inner part of the side is
`x (i+1)`. -/
theorem fr_ex {i : ℕ} (hi : i < k) :
    frPerm G.f (G.Outer (ringSide G x k)) (G.e (x i)) = x ((i + 1) % k) := by
  classical
  have hk : 0 < k := by omega
  set K := ringSide G x k
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have hb : ∀ {l}, l < k → G.InX x k (x l) ∧ G.InX x k (G.e (x l)) :=
    fun {l} hl => ⟨⟨l, hl, Or.inl rfl⟩, ⟨l, hl, Or.inr rfl⟩⟩
  have hi' := Nat.mod_lt (i + 1) hk
  have hne : G.e (x i) ≠ x ((i + 1) % k) := fun h => by
    have := hX _ i hi' hi (Or.inr h.symm)
    rcases Nat.lt_or_eq_of_le (show i + 1 ≤ k by omega) with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at this; omega
    · rw [h1, Nat.mod_self] at this; omega
  obtain ⟨j, hj, hmin⟩ := firstHit (B := G.InX x k) (hb hi).2 (hb hi').1 hne (hR i hi)
    (fun w hw hs => (bad_face' hF hR hi hw ((hR i hi).symm.trans hs)).symm)
  -- the start of the walk is on the side
  have hstart : K (G.f (G.e (x i))) := by
    have := cutF_f hp hX k le_rfl (x i); rw [ite_eq_left (hb hi).1] at this
    have h1 : (cutF G x k).Conn (x i) (G.f (G.e (x i))) := by
      rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    exact hS.trans (hS.symm h1) (side_x hp hX hF hR hi)
  apply frPerm_eq _ _ (fun h => side_ex hp hk2 hX hF hR hP hi h.1)
  refine ⟨j + 1, by omega, by rw [iterate_succ_apply, hj], outer_x hp hk2 hX hF hR hP hi', ?_⟩
  intro l hl0 hl
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  rw [iterate_succ_apply]
  have hl' : l' < j := by omega
  have hw := hmin l' hl'
  have hK : K ((⇑G.f)^[l'] (G.f (G.e (x i)))) :=
    hS.trans (hS.symm (seg_rel hS (cut_step hp hX) _ l' (fun m hm => hmin m (by omega)))) hstart
  exact fun h => h ⟨hK, (side_e hp hX hw).2 hK⟩

include hp hk2 hX hF hR hP in
/-- The hub step goes backwards along the ring. -/
theorem shrink_n_x {i : ℕ} (hi : i < k) (y : {z // G.Outer (ringSide G x k) z})
    (hy : y.1 = x ((i + 1) % k)) : ((G.shrink (G.Outer (ringSide G x k))).n y).1 = x i := by
  have h1 := ordO hp (ringSide G x k) y
  rw [hy, ← fr_ex hp hk2 hX hF hR hP hi] at h1
  exact G.e.injective ((frPerm G.f _).injective h1)

include hp hk2 hX hF hR hP in
theorem rd_x (j : ℕ) (hj : j ≤ k) :
    ((G.shrink (G.Outer (ringSide G x k))).rd ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ j).1 =
      x (if j = 0 then 0 else k - j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    unfold rd at ih ⊢
    rw [iterate_succ_apply']
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · apply shrink_n_x hp hk2 hX hF hR hP (i := k - 1) (by omega)
      rw [ih (by omega), show k - 1 + 1 = k by omega, Nat.mod_self]; rfl
    · rw [ite_eq_right (by omega)]
      apply shrink_n_x hp hk2 hX hF hR hP (i := k - (j + 1)) (by omega)
      rw [ih (by omega), ite_eq_right (by omega), show k - (j + 1) + 1 = k - j by omega,
        Nat.mod_eq_of_lt (by omega)]

include hp hk2 hX hF hR hP in
theorem ring_hper :
    minimalPeriod (G.shrink (G.Outer (ringSide G x k))).n
      ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ = k := by
  set O := G.shrink (G.Outer (ringSide G x k))
  set r0 : {z // G.Outer (ringSide G x k) z} := ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩
  have hrd := rd_x hp hk2 hX hF hR hP (k := k)
  have hpk : IsPeriodicPt O.n k r0 := by
    apply Subtype.ext
    have := hrd k le_rfl; unfold rd at this
    rw [this, ite_eq_right (by omega), Nat.sub_self]
  apply le_antisymm (hpk.minimalPeriod_le (by omega))
  by_contra hlt
  push Not at hlt
  have hpos := periodic_pos O.n r0
  have h1 : (⇑O.n)^[minimalPeriod O.n r0] r0 = r0 := iterate_minimalPeriod
  have h2 := hrd _ hlt.le; unfold rd at h2
  rw [h1, ite_eq_right (by omega)] at h2
  have := hX _ 0 (by omega) (by omega) (Or.inl h2.symm); omega

include hp hk2 hX hF hR hP in
theorem ring_hcut (s : D) (hs : G.CutK (ringSide G x k) s) :
    ∃ i < k, s = ((G.shrink (G.Outer (ringSide G x k))).rd
      ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ i).1 := by
  obtain ⟨m, hm, rfl⟩ := (side_cut_iff hp hk2 hX hF hR hP s).1 hs
  by_cases h0 : m = 0
  · subst h0; exact ⟨0, by omega, rfl⟩
  · refine ⟨k - m, by omega, ?_⟩
    rw [rd_x hp hk2 hX hF hR hP _ (by omega), ite_eq_right (by omega), show k - (k - m) = m by omega]

include hp hk2 hX hF hR hP in
theorem ring_hface (i m : ℕ) (hi : i < k) (hm : m < k)
    (h : G.f.SameCycle ((G.shrink (G.Outer (ringSide G x k))).rd
      ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ i).1
      ((G.shrink (G.Outer (ringSide G x k))).rd
      ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ m).1) : i = m := by
  rw [rd_x hp hk2 hX hF hR hP _ hi.le, rd_x hp hk2 hX hF hR hP _ hm.le] at h
  have := hF _ _ (by split_ifs <;> omega) (by split_ifs <;> omega) h
  split_ifs at this <;> omega

include hp hk2 hX hF hR hP in
/-- **Birkhoff for face rings.** A ring of at most four distinct faces, with a whole face on each
side of it, cannot occur in a face-minimal counterexample. -/
theorem ring_birkhoff (hb : G.Bridgeless) (hmin : G.MinBelow) (hk4 : k ≤ 4)
    (hin : ∃ z, ∀ i, G.Inner (ringSide G x k) ((⇑G.f)^[i] z))
    (hout : ∃ z, ∀ i, G.Inner (Kc (ringSide G x k)) ((⇑G.f)^[i] z)) : G.FourColorable := by
  have h0 : G.CutK (ringSide G x k) (x 0) := (side_cut_iff hp hk2 hX hF hR hP _).2 ⟨0, by omega, rfl⟩
  rcases Nat.lt_or_eq_of_le hk4 with h | h
  · exact cut_le3 hp side_nclosed ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ h0 (by omega)
      (ring_hper hp hk2 hX hF hR hP) (ring_hcut hp hk2 hX hF hR hP)
      (ring_hface hp hk2 hX hF hR hP) hP hb hmin (by omega) hin hout
  · exact cut_eq4 hp side_nclosed ⟨x 0, outer_x hp hk2 hX hF hR hP (by omega)⟩ h0 (by omega)
      (ring_hper hp hk2 hX hF hR hP) (ring_hcut hp hk2 hX hF hR hP)
      (ring_hface hp hk2 hX hF hR hP) hP hb hmin h hin hout

include hp hX in
/-- A face that meets no ring edge lies wholly on one side of the ring. -/
theorem face_side {z : D} (hz : ∀ i, ¬ G.InX x k ((⇑G.f)^[i] z)) :
    (∀ i, G.Inner (ringSide G x k) ((⇑G.f)^[i] z)) ∨
      (∀ i, G.Inner (Kc (ringSide G x k)) ((⇑G.f)^[i] z)) := by
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have hc : ∀ i, (cutF G x k).Conn z ((⇑G.f)^[i] z) :=
    fun i => seg_rel hS (cut_step hp hX) z i (fun l _ => hz l)
  by_cases h : ringSide G x k z
  · left; intro i
    have h1 : ringSide G x k ((⇑G.f)^[i] z) := hS.trans (hS.symm (hc i)) h
    exact ⟨h1, (side_e hp hX (hz i)).2 h1⟩
  · right; intro i
    have h1 : ¬ ringSide G x k ((⇑G.f)^[i] z) := fun h' => h (hS.trans (hc i) h')
    exact ⟨h1, fun h' => h1 ((side_e hp hX (hz i)).1 h')⟩

include hk2 hR in
/-- A face that is not a ring face meets no ring edge. -/
theorem nonring {z : D} (hz : ∀ j < k, ¬ G.f.SameCycle (x j) z) :
    ∀ i, ¬ G.InX x k ((⇑G.f)^[i] z) := by
  have hk : 0 < k := by omega
  rintro i ⟨l, hl, h | h⟩
  · exact hz l hl (by rw [← h]; exact (sameCycle_iter G.f i z).symm)
  · have h3 : G.f.SameCycle (G.e (x l)) z := by rw [← h]; exact (sameCycle_iter G.f i z).symm
    exact hz _ (Nat.mod_lt _ hk) ((hR l hl).symm.trans h3)

include hp hk2 hX hF hR hP in
/-- The third face at the `K`-end of a ring edge, when it is not a ring face, is a whole face of
the side `K`. -/
theorem whole_K {i : ℕ} (hi : i < k) (hw : ¬ G.InX x k (G.f (G.e (x i))))
    (hz : ∀ j < k, ¬ G.f.SameCycle (x j) (G.e (G.f (G.e (x i))))) :
    ∃ z, ∀ m, G.Inner (ringSide G x k) ((⇑G.f)^[m] z) := by
  classical
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have hK : ringSide G x k (G.f (G.e (x i))) := by
    have := cutF_f hp hX k le_rfl (x i); rw [ite_eq_left ⟨i, hi, Or.inl rfl⟩] at this
    have h1 : (cutF G x k).Conn (x i) (G.f (G.e (x i))) := by
      rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    exact hS.trans (hS.symm h1) (side_x hp hX hF hR hi)
  have hK2 := (side_e hp hX hw).2 hK
  refine ⟨G.e (G.f (G.e (x i))), ?_⟩
  rcases face_side hp hX (nonring hk2 hR hz) with h | h
  · exact h
  · exact absurd hK2 (h 0).1

include hp hk2 hX hF hR hP in
/-- The third face at the `Kᶜ`-end of a ring edge, when it is not a ring face, is a whole face of
the other side. -/
theorem whole_Kc {i : ℕ} (hi : i < k) (hw : ¬ G.InX x k (G.f (x i)))
    (hz : ∀ j < k, ¬ G.f.SameCycle (x j) (G.e (G.f (x i)))) :
    ∃ z, ∀ m, G.Inner (Kc (ringSide G x k)) ((⇑G.f)^[m] z) := by
  classical
  have hS : Equivalence (cutF G x k).Conn := EqvGen.is_equivalence _
  have hK : ¬ ringSide G x k (G.f (x i)) := by
    have := cutF_f hp hX k le_rfl (G.e (x i))
    rw [ite_eq_left ⟨i, hi, Or.inr rfl⟩, (hp _).1] at this
    have h1 : (cutF G x k).Conn (G.e (x i)) (G.f (x i)) := by
      rw [← this]; exact EqvGen.rel _ _ (Or.inr (Or.inr rfl))
    exact fun h => side_ex hp hk2 hX hF hR hP hi (hS.trans h1 h)
  have hK2 : ¬ ringSide G x k (G.e (G.f (x i))) := fun h => hK ((side_e hp hX hw).1 h)
  refine ⟨G.e (G.f (x i)), ?_⟩
  rcases face_side hp hX (nonring hk2 hR hz) with h | h
  · exact absurd (h 0).1 hK2
  · exact h

end Side

end FCT.Map

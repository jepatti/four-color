import FCT.RingFacts
import FCT.Faces
import FCT.Bulk.Assemble
import FCT.AddEdge

/-!
# Cuts: gluing colorings of the two sides of an edge cut

`K` is a union of nodes. Its *cut darts* are the darts `s ∈ K` with `e s ∉ K`.
`O = G.shrink (Outer K)` contracts the `K` side to one node (the hub), and
`I = G.shrink (Outer Kᶜ)` contracts the other side. When the cut darts form one hub node of
`O` (read from `r0` as `d i = n^i r0`) and no face of `G` meets two cut darts, the hub of `I`
is the same cycle of darts `e (d i)` in the opposite order, and colorings of `O` and `I`
whose traces agree glue to a coloring of `G` (`cut_glue`).
Ours; nothing here comes from the Lean port.
-/

namespace FCT.Map

open Equiv Function FCT.Dred

universe u

variable {D : Type u} [DecidableEq D] [Finite D] (G : Map D)

/-- Cut darts on the `K` side. -/
def CutK (K : D → Prop) (s : D) : Prop := K s ∧ ¬ K (G.e s)

/-- Complement. -/
def Kc (K : D → Prop) : D → Prop := fun z => ¬ K z

theorem nclosed_kc {K : D → Prop} (hK : G.NClosed K) : G.NClosed (Kc K) := by
  intro z; unfold Kc; rw [hK z]

variable {G}

/-- The first-return of `f` to the outside of `K`, applied after `e`, is `n⁻¹` in `O`. -/
theorem shrink_fe (hp : G.Plain) (K : D → Prop) (x : {z // G.Outer K z}) :
    frPerm G.f (G.Outer K) (G.e x.1) = ((G.shrink (G.Outer K)).n.symm x).1 := by
  rw [← f_e_eq, shrink_f, shrink_e G hp (G.outer_eclosed hp K)]

/-- `ordO`: in `O`, `f (e (n y)) = y`. -/
theorem ordO (hp : G.Plain) (K : D → Prop) (y : {z // G.Outer K z}) :
    frPerm G.f (G.Outer K) (G.e ((G.shrink (G.Outer K)).n y).1) = y.1 := by
  rw [shrink_fe hp]; simp

/-- The hub step keeps cut darts. -/
theorem cutK_n (hp : G.Plain) {K : D → Prop} (hK : G.NClosed K) (y : {z // G.Outer K z})
    (hy : G.CutK K y.1) : G.CutK K ((G.shrink (G.Outer K)).n y).1 := by
  set z := ((G.shrink (G.Outer K)).n y).1 with hz
  have hzO : G.Outer K z := ((G.shrink (G.Outer K)).n y).2
  have hez : G.Outer K (G.e z) := (G.outer_eclosed hp K z).2 hzO
  have h := ordO hp K y
  rw [← hz] at h
  obtain ⟨j, hj, hyj, -, hI⟩ := isFR_frPerm G.f (G.Outer K) hez
  rw [h] at hyj
  have hKz : K z := by
    by_contra hKz
    have h1 : ¬ K (G.f (G.e z)) := by
      rw [f_e_eq, G.nclosed_symm hK]; exact hKz
    rcases Nat.lt_or_ge 1 j with h2 | h2
    · have := hI 1 Nat.one_pos h2
      simp only [Function.iterate_one] at this
      exact this (fun hh => h1 hh.1)
    · have : j = 1 := by omega
      subst this
      simp only [Function.iterate_one] at hyj
      exact h1 (hyj ▸ hy.1)
  exact ⟨hKz, fun h' => hzO ⟨hKz, h'⟩⟩

/-- Cut darts of the hub `n^i r0`. -/
theorem cutK_rd (hp : G.Plain) {K : D → Prop} (hK : G.NClosed K) (r0 : {z // G.Outer K z})
    (h0 : G.CutK K r0.1) (i : ℕ) : G.CutK K ((G.shrink (G.Outer K)).rd r0 i).1 := by
  induction i with
  | zero => exact h0
  | succ i ih =>
    show G.CutK K ((G.shrink (G.Outer K)).n^[i + 1] r0).1
    rw [Function.iterate_succ_apply']
    exact cutK_n hp hK _ ih

open FCT.Bulk in
theorem ringVec_reverse {n : ℕ} {v : List ℕ} (h : RingVec n v) : RingVec n v.reverse := by
  obtain ⟨hl, hd, hp, hw⟩ := h
  have g : ∀ j, j ≤ n → Dred.get v.reverse j = Dred.get v (n - j) := by
    intro j hj; rw [get_reverse (by rw [hl]; omega), hl, Nat.add_sub_cancel]
  refine ⟨by rw [List.length_reverse, hl], fun d hd' => hd d (List.mem_reverse.1 hd'),
    fun p h1 h2 => ?_, ?_⟩
  · rw [g p h2, g (p - 1) (by omega), Nat.xor_comm]
    have := hp (n - p + 1) (by omega) (by omega)
    rwa [show n - p + 1 - 1 = n - p by omega, show n - p + 1 = n - (p - 1) by omega] at this
  · rw [g 0 (by omega), g n le_rfl, Nat.sub_zero, Nat.sub_self, Nat.xor_comm]; exact hw

open FCT.Bulk in
theorem not_ringVec0 {v : List ℕ} (h : RingVec 0 v) : False := h.2.2.2 (Nat.xor_self _)

open FCT.Bulk in
/-- Two nonempty permutation-closed sets of proper ring vectors of length `≤ 3` meet. -/
theorem meet_le3 {k : ℕ} (hk : 0 < k) (hk3 : k ≤ 3) {Λ1 Λ2 : List ℕ → Prop}
    (hP1 : PermClosed Λ1) (hP2 : PermClosed Λ2)
    (hR1 : ∀ v, Λ1 v → RingVec (k - 1) v) (hR2 : ∀ v, Λ2 v → RingVec (k - 1) v)
    (h1 : ∃ v, Λ1 v) (h2 : ∃ v, Λ2 v) : ∃ v, Λ1 v ∧ Λ2 v := by
  interval_cases k
  · obtain ⟨v, hv⟩ := h1; exact (not_ringVec0 (hR1 v hv)).elim
  · exact meet2 hP1 hP2 hR1 hR2 h1 h2
  · exact meet3 hP1 hP2 hR1 hR2 h1 h2

/-- A map with fewer faces than `G` (all of whose smaller maps are colorable) has a coloring
separating two darts of one node that lie on different faces: add an edge between them. -/
theorem split_color (hmin : G.MinBelow) {E : Type u} [DecidableEq E] [Finite E] (M : Map E)
    (hP : M.Planar) (hp : M.Plain) (hb : M.Bridgeless) (hfew : orbits M.f < orbits G.f)
    {a b : E} (hab : a ≠ b) (hn : M.n.SameCycle a b) (hf : ¬ M.f.SameCycle a b) :
    ∃ κ, M.Coloring κ ∧ κ a ≠ κ b := by
  obtain ⟨κ, hκ⟩ := hmin _ (splitNode M a b) (split_planar hab hn hf hP) (split_plain hp)
    (split_bridgeless hab hb hf) (by rw [split_faces hab]; exact hfew)
  exact ⟨_, split_coloring hab hκ⟩

theorem sameCycle_shrink_f {K : D → Prop} {x y : {z // K z}}
    (h : (G.shrink K).f.SameCycle x y) : G.f.SameCycle x.1 y.1 :=
  sameCycle_of_frPerm G.f K ((Perm.sameCycle_subtypePerm (h := (G.ctr_invariant K).f)).1 h)

section Hub

variable (hp : G.Plain) {K : D → Prop} (hK : G.NClosed K) (r0 : {z // G.Outer K z})
  (h0 : G.CutK K r0.1) {k : ℕ} (hk : 0 < k)
  (hper : minimalPeriod (G.shrink (G.Outer K)).n r0 = k)
  (hcut : ∀ s, G.CutK K s → ∃ i < k, s = ((G.shrink (G.Outer K)).rd r0 i).1)
  (hface : ∀ i m, i < k → m < k →
    G.f.SameCycle ((G.shrink (G.Outer K)).rd r0 i).1 ((G.shrink (G.Outer K)).rd r0 m).1 → i = m)

include hp hK h0 hk hper hcut hface in
/-- `ordT`: the first return to the outside of `Kᶜ` from the cut dart `d i` is `e (d (i+1))`. -/
theorem ordT (i : ℕ) (hi : i < k) :
    frPerm G.f (G.Outer (Kc K)) ((G.shrink (G.Outer K)).rd r0 i).1 =
      G.e ((G.shrink (G.Outer K)).rd r0 (i + 1)).1 := by
  set O := G.shrink (G.Outer K)
  have rdm := rd_mod' (O := O) (r0 := r0) hper
  have hc := cutK_rd hp hK r0 h0 i
  have hdi : G.Outer (Kc K) (O.rd r0 i).1 := fun h => h.1 hc.1
  obtain ⟨j, hj, hyj, hyO, hI⟩ := isFR_frPerm G.f (G.Outer (Kc K)) hdi
  set y := frPerm G.f (G.Outer (Kc K)) (O.rd r0 i).1 with hy
  -- the step before `y` leaves `K` across an edge
  have hny : ¬ K y := by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hyj, Function.iterate_succ_apply']
    set w := (⇑G.f)^[j'] (O.rd r0 i).1
    have hew : ¬ K (G.e w) := by
      rcases Nat.eq_zero_or_pos j' with h | h
      · subst h; exact hc.2
      · have := hI j' h (by omega)
        by_contra hh; exact this (fun h' => h'.2 hh)
    rw [show G.f w = G.f (G.e (G.e w)) by rw [(hp w).1], f_e_eq, G.nclosed_symm hK]
    exact hew
  have hey : G.CutK K (G.e y) := by
    refine ⟨?_, by rw [(hp y).1]; exact hny⟩
    by_contra h; exact hyO ⟨hny, h⟩
  obtain ⟨j2, hj2, hj2e⟩ := hcut _ hey
  -- `y = e (d j2)`, and the face of `y` meets `d (j2 - 1)`
  set m := (j2 + k - 1) % k with hm
  have hdm : O.rd r0 (m + 1) = O.rd r0 j2 := by
    rw [rdm (m + 1), rdm j2, hm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j2 + k - 1 + 1 = j2 + k by omega, Nat.add_mod_right]
  have h1 : G.f.SameCycle (O.rd r0 i).1 y := by
    rw [hyj]; exact sameCycle_iter _ _ _
  have h2 : G.f.SameCycle y (O.rd r0 m).1 := by
    have := ordO hp K (O.rd r0 m)
    rw [show O.n (O.rd r0 m) = O.rd r0 (m + 1) from (iterate_succ_apply' _ _ _).symm, hdm,
      ← hj2e, (hp y).1] at this
    rw [← this]
    exact sameCycle_of_frPerm G.f (G.Outer K) ⟨1, by simp⟩
  have him := hface i m hi (Nat.mod_lt _ hk) (h1.trans h2)
  rw [him, hdm, ← hj2e, (hp y).1]

/-- The `Kᶜ`-side dart `e (d i)`, kept in `I`. -/
noncomputable def dI (i : ℕ) : {z // G.Outer (Kc K) z} :=
  ⟨G.e ((G.shrink (G.Outer K)).rd r0 i).1, fun h => h.2 (by
    rw [(hp _).1]; exact (cutK_rd hp hK r0 h0 i).1)⟩

/-- The cut dart `d i`, kept in `I`. -/
noncomputable def dK (i : ℕ) : {z // G.Outer (Kc K) z} :=
  ⟨((G.shrink (G.Outer K)).rd r0 i).1, fun h => h.1 (cutK_rd hp hK r0 h0 i).1⟩

include hper in
theorem dI_mod (i : ℕ) : dI hp hK r0 h0 i = dI hp hK r0 h0 (i % k) := by
  unfold dI; congr 2; rw [rd_mod' hper]

include hp hK h0 hk hper hcut hface in
theorem I_f_dK (i : ℕ) (hi : i < k) :
    (G.shrink (G.Outer (Kc K))).f (dK hp hK r0 h0 i) = dI hp hK r0 h0 (i + 1) :=
  Subtype.ext (by rw [shrink_f]; exact ordT hp hK r0 h0 hk hper hcut hface i hi)

theorem I_e_dI (i : ℕ) :
    (G.shrink (G.Outer (Kc K))).e (dI hp hK r0 h0 i) = dK hp hK r0 h0 i :=
  Subtype.ext (by rw [shrink_e G hp (G.outer_eclosed hp _)]; exact (hp _).1)

include hp hK h0 hk hper hcut hface in
theorem I_n_dI (i : ℕ) :
    (G.shrink (G.Outer (Kc K))).n (dI hp hK r0 h0 (i + 1)) = dI hp hK r0 h0 i := by
  set I := G.shrink (G.Outer (Kc K))
  have h1 : dI hp hK r0 h0 (i + 1) = dI hp hK r0 h0 (i % k + 1) := by
    rw [dI_mod hp hK r0 h0 hper (i + 1), dI_mod hp hK r0 h0 hper (i % k + 1), Nat.mod_add_mod]
  have h2 : I.f (I.e (dI hp hK r0 h0 (i % k))) = I.n.symm (dI hp hK r0 h0 (i % k)) := f_e_eq _ _
  rw [I_e_dI, I_f_dK hp hK r0 h0 hk hper hcut hface _ (Nat.mod_lt _ hk)] at h2
  rw [h1, h2, Equiv.apply_symm_apply, ← dI_mod hp hK r0 h0 hper]

include hp hK h0 hk hper hcut hface in
theorem I_rd (j : ℕ) :
    (G.shrink (G.Outer (Kc K))).rd (dI hp hK r0 h0 0) j = dI hp hK r0 h0 (j * (k - 1)) := by
  induction j with
  | zero => simp [rd]
  | succ j ih =>
    show (⇑(G.shrink (G.Outer (Kc K))).n)^[j + 1] _ = _
    rw [iterate_succ_apply']
    show (G.shrink (G.Outer (Kc K))).n ((G.shrink (G.Outer (Kc K))).rd _ j) = _
    rw [ih, dI_mod hp hK r0 h0 hper (j * (k - 1)),
      show (j * (k - 1)) % k = ((j + 1) * (k - 1) + 1) % k by
        rw [show (j + 1) * (k - 1) + 1 = j * (k - 1) + k by
          rw [Nat.add_mul, one_mul]; omega, Nat.add_mod_right],
      ← dI_mod hp hK r0 h0 hper, I_n_dI hp hK r0 h0 hk hper hcut hface]

theorem modEq_rev {k i : ℕ} (hi : i < k) : ((k - 1 - i) * (k - 1)) % k = (i + 1) % k := by
  set a := k - 1 - i
  have e1 : a * (k - 1) + a = a * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · omega
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [Nat.mul_add]
  have e2 : (i + 1) + a = k := by omega
  have : a * (k - 1) ≡ i + 1 [MOD k] := by
    apply Nat.ModEq.add_right_cancel' a
    rw [e1, e2]
    exact (Nat.modEq_zero_iff_dvd.2 (Dvd.intro_left a rfl)).trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm
  exact this

include hp hK h0 hk hper hcut hface in
theorem dI_inj {a b : ℕ} (ha : a < k) (hb : b < k)
    (h : dI hp hK r0 h0 a = dI hp hK r0 h0 b) : a = b := by
  have h1 : ((G.shrink (G.Outer K)).rd r0 a).1 = ((G.shrink (G.Outer K)).rd r0 b).1 := by
    have := congrArg (fun z => G.e z.1) h
    simpa [dI, (hp _).1] using this
  exact iter_inj _ _ (hper ▸ ha) (hper ▸ hb) (Subtype.ext h1)

include hp hK h0 hk hper hcut hface in
theorem I_period :
    minimalPeriod (G.shrink (G.Outer (Kc K))).n (dI hp hK r0 h0 0) = k := by
  set I := G.shrink (G.Outer (Kc K))
  have hP : IsPeriodicPt I.n k (dI hp hK r0 h0 0) := by
    show I.rd _ k = _
    rw [I_rd hp hK r0 h0 hk hper hcut hface, dI_mod hp hK r0 h0 hper, Nat.mul_mod_right]
  have hpos := hP.minimalPeriod_pos hk
  have hle := hP.minimalPeriod_le hk
  by_contra hne
  set p := minimalPeriod I.n (dI hp hK r0 h0 0)
  have hlt : p < k := lt_of_le_of_ne hle hne
  have h1 : I.rd (dI hp hK r0 h0 0) p = dI hp hK r0 h0 0 := iterate_minimalPeriod
  rw [I_rd hp hK r0 h0 hk hper hcut hface, dI_mod hp hK r0 h0 hper] at h1
  have h2 := dI_inj hp hK r0 h0 hk hper hcut hface (Nat.mod_lt _ hk) hk h1
  -- `p (k - 1) ≡ 0` forces `k ∣ p`
  have h3 : (p * (k - 1) + p) % k = p % k := by rw [Nat.add_mod, h2]; simp
  have h4 : p * (k - 1) + p = p * k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [Nat.mul_add]
  rw [h4, Nat.mul_mod_left, Nat.mod_eq_of_lt hlt] at h3
  omega

include hp hK h0 hk hper hcut hface in
/-- **Cut gluing.** Colorings of `O` and `I` that agree on the cut darts glue. -/
theorem cut_glue {κO : {z // G.Outer K z} → Fin 4} (hO : (G.shrink (G.Outer K)).Coloring κO)
    {κI : {z // G.Outer (Kc K) z} → Fin 4} (hI : (G.shrink (G.Outer (Kc K))).Coloring κI)
    (htr : ∀ i < k, κO ((G.shrink (G.Outer K)).rd r0 i) = κI (dK hp hK r0 h0 i)) :
    G.FourColorable := by
  classical
  have hOc : ∀ z, K z → G.Outer (Kc K) z := fun z hz h => h.1 hz
  refine G.glue hp hK hO (liftCol κI) ?_ ?_ ?_
  · intro z hz
    rw [liftCol_of κI (hOc _ hz.2), liftCol_of κI (hOc _ hz.1)]
    have := (hI ⟨z, hOc _ hz.1⟩).2
    rwa [show (G.shrink (G.Outer (Kc K))).e ⟨z, hOc _ hz.1⟩ = ⟨G.e z, hOc _ hz.2⟩ from
      Subtype.ext (shrink_e G hp (G.outer_eclosed hp _) _)] at this
  · intro z hz
    have hf := G.mem_f_of_inner hp hK hz
    rw [liftCol_of κI (hOc _ hf), liftCol_of κI (hOc _ hz.1)]
    have := (hI ⟨z, hOc _ hz.1⟩).1
    rwa [show (G.shrink (G.Outer (Kc K))).f ⟨z, hOc _ hz.1⟩ = ⟨G.f z, hOc _ hf⟩ from
      Subtype.ext (by rw [shrink_f]; exact frPerm_eq_of_mem _ _ (hOc _ hz.1) (hOc _ hf))] at this
  · intro s hs hes
    obtain ⟨i, hi, rfl⟩ := hcut s ⟨hs, hes⟩
    rw [liftCol_of κO ((G.shrink (G.Outer K)).rd r0 i).2, liftCol_of κI (hOc _ hs)]
    exact htr i hi

include hp hK h0 hk hper hcut hface in
/-- **Cut gluing by traces.** If a vector is the hub trace of a coloring of `O` and its reverse
is the hub trace of a coloring of `I`, then `G` is four-colorable. -/
theorem cut_of_meet (h : ∃ v, (G.shrink (G.Outer K)).nodeSet r0 k v ∧
    (G.shrink (G.Outer (Kc K))).nodeSet (dI hp hK r0 h0 0) k v.reverse) : G.FourColorable := by
  obtain ⟨v, ⟨κO, hO, rfl⟩, ⟨κI, hI, hrev⟩⟩ := h
  refine cut_glue hp hK r0 h0 hk hper hcut hface hO hI fun i hi => Fin.ext ?_
  have hl := nodeVec_length (O := G.shrink (G.Outer K)) (r0 := r0) (k := k) κO
  rw [← get_nodeVec κO hi]
  have e1 := get_reverse (v := (G.shrink (G.Outer K)).nodeVec r0 k κO) (i := k - 1 - i)
    (by rw [hl]; omega)
  rw [hl, show k - 1 - (k - 1 - i) = i by omega, hrev,
    get_nodeVec κI (show k - 1 - i < k by omega), I_rd hp hK r0 h0 hk hper hcut hface,
    dI_mod hp hK r0 h0 hper, modEq_rev hi, ← dI_mod hp hK r0 h0 hper,
    ← I_f_dK hp hK r0 h0 hk hper hcut hface i hi, (hI _).1] at e1
  exact e1.symm

open FCT.Bulk in
include hp hK h0 hk hper hcut hface in
/-- The two hub trace sets of a cut (the `I` one read backwards) are Kempe closed,
permutation closed, proper, and nonempty when both sides are colorable. -/
theorem cut_sets (hP : G.Planar) :
    KClosed ((G.shrink (G.Outer K)).nodeSet r0 k) ∧ PermClosed ((G.shrink (G.Outer K)).nodeSet r0 k) ∧
    (∀ v, (G.shrink (G.Outer K)).nodeSet r0 k v → RingVec (k - 1) v) ∧
    KClosed (fun v => (G.shrink (G.Outer (Kc K))).nodeSet (dI hp hK r0 h0 0) k v.reverse) ∧
    PermClosed (fun v => (G.shrink (G.Outer (Kc K))).nodeSet (dI hp hK r0 h0 0) k v.reverse) ∧
    (∀ v, (G.shrink (G.Outer (Kc K))).nodeSet (dI hp hK r0 h0 0) k v.reverse → RingVec (k - 1) v) := by
  have hOP := G.planar_shrink hp (G.outer_eclosed hp K) hP
  have hOp := G.plain_shrink hp (G.outer_eclosed hp K)
  have hIP := G.planar_shrink hp (G.outer_eclosed hp (Kc K)) hP
  have hIp := G.plain_shrink hp (G.outer_eclosed hp (Kc K))
  have hIper := I_period hp hK r0 h0 hk hper hcut hface
  have hk' : k = k - 1 + 1 := by omega
  refine ⟨nodeSet_kclosed hOP hOp hk hper, nodeSet_perm, fun v hv => ?_,
    kclosed_reverse (nodeSet_kclosed hIP hIp hk hIper), permClosed_reverse nodeSet_perm,
    fun v hv => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := nodeSet_proper hk hper v hv
    exact ringVec_of_proper (hk' ▸ h1) h2 (hk' ▸ h3)
  · obtain ⟨h1, h2, h3⟩ := nodeSet_proper hk hIper _ hv
    have := ringVec_of_proper (n := k - 1) (hk' ▸ h1) h2 (hk' ▸ h3)
    simpa using ringVec_reverse this

include hp hK h0 hk hper hcut hface in
/-- **Birkhoff, cuts of size at most 3.** In a planar, plain, bridgeless map all of whose maps
with fewer faces are colorable, a cut of size `≤ 3` whose hub is one node, whose faces each
meet the cut at most once on the `K` side, and with a whole face on each side, cannot stop
`G` from being colorable. -/
theorem cut_le3 (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow) (hk3 : k ≤ 3)
    (hin : ∃ z, ∀ i, G.Inner K ((⇑G.f)^[i] z)) (hout : ∃ z, ∀ i, G.Inner (Kc K) ((⇑G.f)^[i] z)) :
    G.FourColorable := by
  classical
  obtain ⟨hK1, hP1, hR1, hK2, hP2, hR2⟩ := cut_sets hp hK r0 h0 hk hper hcut hface hP
  obtain ⟨zi, hzi⟩ := hin
  obtain ⟨zo, hzo⟩ := hout
  obtain ⟨κO, hO⟩ := hmin _ (G.shrink (G.Outer K)) (G.planar_shrink hp (G.outer_eclosed hp K) hP)
    (G.plain_shrink hp (G.outer_eclosed hp K)) (G.bridgeless_shrink hp (G.outer_eclosed hp K) hb)
    (G.faces_shrink_lt _ (z := zi) fun i h => h (hzi i))
  obtain ⟨κI, hI⟩ := hmin _ (G.shrink (G.Outer (Kc K)))
    (G.planar_shrink hp (G.outer_eclosed hp _) hP)
    (G.plain_shrink hp (G.outer_eclosed hp _)) (G.bridgeless_shrink hp (G.outer_eclosed hp _) hb)
    (G.faces_shrink_lt _ (z := zo) fun i h => h (hzo i))
  apply cut_of_meet hp hK r0 h0 hk hper hcut hface
  exact meet_le3 hk hk3 hP1 hP2 hR1 hR2 ⟨_, κO, hO, rfl⟩ ⟨((G.shrink (G.Outer (Kc K))).nodeVec (dI hp hK r0 h0 0) k κI).reverse, κI, hI,
    List.reverse_reverse _⟩

include hface in
theorem O_face_ne {a b : ℕ} (ha : a < k) (hb : b < k) (hab : a ≠ b) :
    ¬ (G.shrink (G.Outer K)).f.SameCycle ((G.shrink (G.Outer K)).rd r0 a)
      ((G.shrink (G.Outer K)).rd r0 b) :=
  fun h => hab (hface a b ha hb (sameCycle_shrink_f h))

include hp hK h0 hface in
theorem I_face_ne {a b : ℕ} (ha : a < k) (hb : b < k) (hab : a ≠ b) :
    ¬ (G.shrink (G.Outer (Kc K))).f.SameCycle (dI hp hK r0 h0 (a + 1)) (dI hp hK r0 h0 (b + 1)) := by
  intro h
  have h1 := sameCycle_shrink_f h
  have e : ∀ c, G.f.SameCycle (dI hp hK r0 h0 (c + 1)).1 ((G.shrink (G.Outer K)).rd r0 c).1 := by
    intro c
    have := ordO hp K ((G.shrink (G.Outer K)).rd r0 c)
    rw [show (G.shrink (G.Outer K)).n ((G.shrink (G.Outer K)).rd r0 c) =
      (G.shrink (G.Outer K)).rd r0 (c + 1) from (iterate_succ_apply' _ _ _).symm] at this
    show G.f.SameCycle (G.e _) _
    rw [← this]
    exact sameCycle_of_frPerm G.f (G.Outer K) ⟨1, by simp⟩
  exact hab (hface a b ha hb (((e a).symm.trans h1).trans (e b)))

theorem rd_sameCycle {E : Type u} (M : Map E) (r : E) (i j : ℕ) :
    M.n.SameCycle (M.rd r i) (M.rd r j) :=
  (sameCycle_iter M.n i r).symm.trans (sameCycle_iter M.n j r)

open FCT.Bulk in
include hp hK h0 hk hper hcut hface in
/-- **Birkhoff, cuts of size 4.** As `cut_le3`, for a cut of size 4. -/
theorem cut_eq4 (hP : G.Planar) (hb : G.Bridgeless) (hmin : G.MinBelow) (hk4 : k = 4)
    (hin : ∃ z, ∀ i, G.Inner K ((⇑G.f)^[i] z)) (hout : ∃ z, ∀ i, G.Inner (Kc K) ((⇑G.f)^[i] z)) :
    G.FourColorable := by
  classical
  subst hk4
  obtain ⟨hK1, hP1, hR1, hK2, hP2, hR2⟩ := cut_sets hp hK r0 h0 hk hper hcut hface hP
  obtain ⟨zi, hzi⟩ := hin
  obtain ⟨zo, hzo⟩ := hout
  set O := G.shrink (G.Outer K)
  set I := G.shrink (G.Outer (Kc K))
  have hOP := G.planar_shrink hp (G.outer_eclosed hp K) hP
  have hOp := G.plain_shrink hp (G.outer_eclosed hp K)
  have hOb := G.bridgeless_shrink hp (G.outer_eclosed hp K) hb
  have hOf : orbits O.f < orbits G.f := G.faces_shrink_lt _ (z := zi) fun i h => h (hzi i)
  have hIP := G.planar_shrink hp (G.outer_eclosed hp (Kc K)) hP
  have hIp := G.plain_shrink hp (G.outer_eclosed hp (Kc K))
  have hIb := G.bridgeless_shrink hp (G.outer_eclosed hp (Kc K)) hb
  have hIf : orbits I.f < orbits G.f := G.faces_shrink_lt _ (z := zo) fun i h => h (hzo i)
  have hIper := I_period hp hK r0 h0 hk hper hcut hface
  have Ord : ∀ a b, a < 4 → b < 4 → a ≠ b → O.rd r0 a ≠ O.rd r0 b :=
    fun a b ha hb hab h => hab (iter_inj _ _ (hper ▸ ha) (hper ▸ hb) h)
  have Ird : ∀ a b, a < 4 → b < 4 → a ≠ b → dI hp hK r0 h0 a ≠ dI hp hK r0 h0 b :=
    fun a b ha hb hab h => hab (dI_inj hp hK r0 h0 hk hper hcut hface ha hb h)
  -- separating colorings of `O`
  have sO : ∀ a b, a < 4 → b < 4 → a ≠ b → ∃ v, O.nodeSet r0 4 v ∧ Dred.get v a ≠ Dred.get v b := by
    intro a b ha hb hab
    obtain ⟨κ, hκ, hne⟩ := split_color hmin O hOP hOp hOb hOf (Ord a b ha hb hab)
      (rd_sameCycle O r0 a b) (O_face_ne r0 hface ha hb hab)
    refine ⟨_, ⟨κ, hκ, rfl⟩, ?_⟩
    rw [get_nodeVec κ ha, get_nodeVec κ hb]
    exact fun h => hne (Fin.ext h)
  -- separating colorings of `I`, at `dI (a+1)` and `dI (b+1)`
  have sI : ∀ a b, a < 4 → b < 4 → a ≠ b → ∃ κ, I.Coloring κ ∧
      κ (dI hp hK r0 h0 (a + 1)) ≠ κ (dI hp hK r0 h0 (b + 1)) := by
    intro a b ha hb hab
    have hd : dI hp hK r0 h0 (a + 1) ≠ dI hp hK r0 h0 (b + 1) := by
      intro h
      rw [dI_mod hp hK r0 h0 hper (a + 1), dI_mod hp hK r0 h0 hper (b + 1)] at h
      have := dI_inj hp hK r0 h0 hk hper hcut hface (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) h
      omega
    have hn : I.n.SameCycle (dI hp hK r0 h0 (a + 1)) (dI hp hK r0 h0 (b + 1)) := by
      have e : ∀ c, dI hp hK r0 h0 (c + 1) = I.rd (dI hp hK r0 h0 0) ((4 - (c + 1) % 4) % 4) := by
        intro c
        rw [I_rd hp hK r0 h0 hk hper hcut hface, dI_mod hp hK r0 h0 hper (c + 1),
          dI_mod hp hK r0 h0 hper ((4 - (c + 1) % 4) % 4 * (4 - 1))]
        congr 1; omega
      rw [e a, e b]; exact rd_sameCycle I _ _ _
    exact split_color hmin I hIP hIp hIb hIf hd hn (I_face_ne hp hK r0 h0 hface ha hb hab)
  have tI : ∀ κ, I.Coloring κ → ∀ j, j < 4 →
      Dred.get (I.nodeVec (dI hp hK r0 h0 0) 4 κ).reverse j = (κ (dI hp hK r0 h0 (j + 1))).val := by
    intro κ hκ j hj
    rw [get_reverse (by rw [nodeVec_length]; exact hj), nodeVec_length,
      get_nodeVec κ (by omega), I_rd hp hK r0 h0 hk hper hcut hface, dI_mod hp hK r0 h0 hper,
      dI_mod hp hK r0 h0 hper (j + 1)]
    congr 3; omega
  have sI' : ∀ a b, a < 4 → b < 4 → a ≠ b → ∃ v, I.nodeSet (dI hp hK r0 h0 0) 4 v.reverse ∧
      Dred.get v a ≠ Dred.get v b := by
    intro a b ha hb hab
    obtain ⟨κ, hκ, hne⟩ := sI a b ha hb hab
    refine ⟨(I.nodeVec (dI hp hK r0 h0 0) 4 κ).reverse, ⟨κ, hκ, (List.reverse_reverse _).symm⟩, ?_⟩
    rw [tI κ hκ a ha, tI κ hκ b hb]
    exact fun h => hne (Fin.ext h)
  apply cut_of_meet hp hK r0 h0 hk hper hcut hface
  exact meet4 hK1 hP1 hR1 hK2 hP2 hR2 (sO 0 2 (by norm_num) (by norm_num) (by norm_num))
    (sO 1 3 (by norm_num) (by norm_num) (by norm_num))
    (sI' 0 2 (by norm_num) (by norm_num) (by norm_num))
    (sI' 1 3 (by norm_num) (by norm_num) (by norm_num))

end Hub

end FCT.Map

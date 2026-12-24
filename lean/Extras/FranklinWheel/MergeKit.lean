module

public import FranklinWheel.Dual
public import FCT.Glue

@[expose] public section

/-!
# Reading a coloring of a merged map

For an `e`-closed set `K` of kept darts, a coloring of `M.merge K` read on the original darts
(`liftCol`) is constant from a kept dart to the next one along its face (`col_f`), and across one
deleted edge (`col_f2`). Along a face with at most one deleted dart it is constant on all kept
darts (`col_face`). And deleting edges between faces of an `f`-closed set `Q` keeps a bridgeless
map bridgeless (`bridgeless_merge`).
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function

universe u

namespace Map

variable {D : Type u} [DecidableEq D] [Finite D] {M : Map D}

theorem f_eq_ninv_e' (hp : M.Plain) (z : D) : M.f z = M.n⁻¹ (M.e z) := M.f_eq_n_inv_e hp z

theorem merge_f_keep (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) (z : {z // K z})
    (hf : K (M.f z.1)) : ((M.merge K).f z).1 = M.f z.1 := by
  rw [merge_f M hp hK, frPerm_eq_of_mem _ _ ((hK z.1).2 z.2) (by rw [← f_eq_ninv_e' hp]; exact hf),
    ← f_eq_ninv_e' hp]

theorem merge_f_del (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) (z : {z // K z})
    (hf : ¬ K (M.f z.1)) (hf2 : K (M.f (M.e (M.f z.1)))) :
    ((M.merge K).f z).1 = M.f (M.e (M.f z.1)) := by
  rw [merge_f M hp hK]
  apply frPerm_eq _ _ ((hK z.1).2 z.2)
  have e1 : M.n⁻¹ (M.e z.1) = M.f z.1 := (f_eq_ninv_e' hp _).symm
  have e2 : M.n⁻¹ (M.f z.1) = M.f (M.e (M.f z.1)) := (M.f_e _).symm
  refine ⟨2, by omega, ?_, hf2, ?_⟩
  · show _ = M.n⁻¹ (M.n⁻¹ _); rw [e1, e2]
  · intro i hi hi2
    obtain rfl : i = 1 := by omega
    show ¬ K (M.n⁻¹ _); rw [e1]; exact hf

section col

variable (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) {κ : {z // K z} → Fin 4}
  (hκ : ∀ z, κ ((M.merge K).f z) = κ z)
include hp hK hκ

theorem col_f {u : D} (hu : K u) (hf : K (M.f u)) : liftCol κ (M.f u) = liftCol κ u := by
  have := hκ ⟨u, hu⟩
  have e : (M.merge K).f ⟨u, hu⟩ = ⟨M.f u, hf⟩ := Subtype.ext (merge_f_keep hp hK _ hf)
  rw [e] at this
  rw [liftCol_of κ hf, liftCol_of κ hu, this]

theorem col_f2 {u : D} (hu : K u) (hf : ¬ K (M.f u)) (hf2 : K (M.f (M.e (M.f u)))) :
    liftCol κ (M.f (M.e (M.f u))) = liftCol κ u := by
  have := hκ ⟨u, hu⟩
  have e : (M.merge K).f ⟨u, hu⟩ = ⟨_, hf2⟩ := Subtype.ext (merge_f_del hp hK _ hf hf2)
  rw [e] at this
  rw [liftCol_of κ hf2, liftCol_of κ hu, this]

/-- Along a face with at most one deleted dart the coloring is constant on the kept darts. -/
theorem col_face {z : D}
    (huniq : ∀ w w', M.f.SameCycle z w → M.f.SameCycle z w' → ¬ K w → ¬ K w' → w = w')
    {w w' : D} (hw : M.f.SameCycle z w) (hw' : M.f.SameCycle z w') (kw : K w) (kw' : K w') :
    liftCol κ w = liftCol κ w' := by
  classical
  -- start at the deleted dart if there is one
  obtain ⟨s, hs, hsd⟩ : ∃ s, M.f.SameCycle z s ∧ ∀ v, M.f.SameCycle z v → ¬ K v → v = s := by
    by_cases hd : ∃ d, M.f.SameCycle z d ∧ ¬ K d
    · obtain ⟨d, hd1, hd2⟩ := hd
      exact ⟨d, hd1, fun v hv hk => huniq v d hv hd1 hk hd2⟩
    · push Not at hd
      exact ⟨z, Perm.SameCycle.refl _ _, fun v hv hk => absurd (hd v hv) hk⟩
  set m := minimalPeriod M.f s
  have hm : 0 < m := periodic_pos M.f s
  have sc : ∀ i, M.f.SameCycle z ((⇑M.f)^[i] s) := fun i => hs.trans (sameCycle_iter M.f i s)
  -- every dart f^i s, 1 ≤ i < m, is kept
  have keepi : ∀ i, 1 ≤ i → i < m → K ((⇑M.f)^[i] s) := by
    intro i h1 h2
    by_contra hk
    exact iter_ne_of_lt M.f (by omega) h2 (hsd _ (sc i) hk)
  have walk : ∀ i, 1 ≤ i → i < m → liftCol κ ((⇑M.f)^[i] s) = liftCol κ (M.f s) := by
    intro i h1 h2
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · rfl
      · rw [iterate_succ_apply', col_f hp hK hκ (keepi i hi (by omega))
          (by rw [← iterate_succ_apply' (⇑M.f)]; exact keepi (i + 1) (by omega) h2), ih hi (by omega)]
  -- any kept dart of the face has the color of `f s`
  have key : ∀ v, M.f.SameCycle z v → K v → liftCol κ v = liftCol κ (M.f s) := by
    intro v hv kv
    obtain ⟨i, hi, rfl⟩ := exists_iter_lt M.f (hs.symm.trans hv)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · -- `v = s` is kept, so the face has no deleted dart
      have hall : ∀ i, 1 ≤ i → i ≤ m → K ((⇑M.f)^[i] s) := by
        intro i h1 h2
        rcases Nat.lt_or_ge i m with h | h
        · exact keepi i h1 h
        · have ims : (⇑M.f)^[m] s = s := iterate_minimalPeriod
          rw [show i = m by omega, ims]; exact kv
      rcases Nat.lt_or_ge 1 m with hm1 | hm1
      · have hl := walk (m - 1) (by omega) (by omega)
        have := col_f hp hK hκ (hall (m - 1) (by omega) (by omega))
          (by rw [← iterate_succ_apply' (⇑M.f), show (m - 1).succ = m by omega]; exact hall m hm le_rfl)
        have ims : (⇑M.f)^[m] s = s := iterate_minimalPeriod
        rw [← iterate_succ_apply' (⇑M.f), show (m - 1).succ = m by omega, ims] at this
        show liftCol κ s = _
        rw [this, hl]
      · have : M.f s = s := by
          have ims : (⇑M.f)^[m] s = s := iterate_minimalPeriod
          rwa [show m = 1 by omega] at ims
        show liftCol κ s = _; rw [this]
    · exact walk i hi0 hi
  rw [key w hw kw, key w' hw' kw']

end col

theorem col_e (hp : M.Plain) {K : D → Prop} (hK : M.EClosed K) {κ : {z // K z} → Fin 4}
    (hκ : (M.merge K).Coloring κ) {u : D} (hu : K u) : liftCol κ (M.e u) ≠ liftCol κ u := by
  have := (hκ ⟨u, hu⟩).2
  have e : (M.merge K).e ⟨u, hu⟩ = ⟨M.e u, (hK u).2 hu⟩ := Subtype.ext (merge_e M hp hK _)
  rw [e] at this
  rw [liftCol_of κ ((hK u).2 hu), liftCol_of κ hu]; exact this


/-- Deleting edges whose two sides lie in an `f`-closed set `Q` keeps a bridgeless map
bridgeless, when every dart outside `Q` is kept. -/
theorem bridgeless_merge (hp : M.Plain) {K Q : D → Prop} (hK : M.EClosed K)
    (hQ : ∀ z, Q (M.f z) ↔ Q z) (hout : ∀ z, ¬ Q z → K z)
    (hin : ∀ z, K z → ¬ (Q z ∧ Q (M.e z))) (hb : M.Bridgeless) : (M.merge K).Bridgeless := by
  set G' := M.merge K
  have hp' := plain_merge M hp hK
  -- outside `Q` the merged faces are the old faces
  have away : ∀ z : {z // K z}, ¬ Q z.1 → ¬ G'.f.SameCycle z (G'.e z) := by
    intro z hz hsc
    have it : ∀ k, ((⇑G'.f)^[k] z).1 = (⇑M.f)^[k] z.1 ∧ ¬ Q ((⇑M.f)^[k] z.1) := by
      intro k
      induction k with
      | zero => exact ⟨rfl, hz⟩
      | succ k ih =>
        rw [iterate_succ_apply', iterate_succ_apply']
        have hq : ¬ Q (M.f ((⇑M.f)^[k] z.1)) := by rw [hQ]; exact ih.2
        refine ⟨?_, hq⟩
        rw [merge_f_keep hp hK _ (by rw [ih.1]; exact hout _ hq), ih.1]
    obtain ⟨k, -, hk⟩ := exists_iter_lt G'.f hsc
    have := (it k).1
    rw [hk, merge_e M hp hK] at this
    exact hb z.1 ⟨k, by rw [zpow_natCast, Perm.coe_pow, ← this]⟩
  intro z hsc
  by_cases hz : Q z.1
  · have hez : ¬ Q (G'.e z).1 := by
      rw [merge_e M hp hK]; exact fun h => hin z.1 z.2 ⟨hz, h⟩
    apply away (G'.e z) hez
    rw [(hp' z).1]; exact hsc.symm
  · exact away z hz hsc

end Map

end FCT

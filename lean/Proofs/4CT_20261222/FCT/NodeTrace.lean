module

public import FCT.KempeRing
public import FCT.Counted

@[expose] public section

/-!
# Color vectors round one node

For a planar plain map `O` and a node through `r0` of size `k`, the set of color vectors
`(κ (n^i r0))_{i<k}` of colorings `κ` is Kempe closed, closed under color permutations, and
consists of proper ring vectors, and has the average property (`nodeSet_ring`).
-/

namespace FCT

open Equiv Function FCT.Dred

universe u

namespace Map

variable {E : Type u} [DecidableEq E] [Finite E] (O : Map E) (r0 : E) (k : ℕ)

theorem fin4_xor_val (a b : Fin 4) : (a ^^^ b).val = a.val ^^^ b.val := by
  revert a b; decide

theorem get_vec {k : ℕ} (g : ℕ → Fin 4) {i : ℕ} (hi : i < k) :
    Dred.get ((List.range k).map (fun i => (g i).val)) i = (g i).val := get_map_range _ hi

/-- The color vector round the node of `r0`. -/
def nodeVec (κ : E → Fin 4) : List ℕ := (List.range k).map (fun i => (κ (O.rd r0 i)).val)

/-- All color vectors round the node. -/
def nodeSet : List ℕ → Prop := fun v => ∃ κ, O.Coloring κ ∧ v = O.nodeVec r0 k κ

variable {O r0 k}

theorem nodeVec_length (κ : E → Fin 4) : (O.nodeVec r0 k κ).length = k := by simp [nodeVec]

theorem get_nodeVec (κ : E → Fin 4) {i : ℕ} (hi : i < k) :
    Dred.get (O.nodeVec r0 k κ) i = (κ (O.rd r0 i)).val := get_vec _ hi

theorem rd_mod' (hper : minimalPeriod O.n r0 = k) (i : ℕ) : O.rd r0 i = O.rd r0 (i % k) := by
  unfold rd; rw [← hper, iterate_mod_minimalPeriod_eq]

/-- The chains of a coloring cut out an admissible partition of the positions. -/
theorem nodeVec_adm (hPO : O.Planar) (hpO : O.Plain) (hk : 0 < k) (hper : minimalPeriod O.n r0 = k) {κ : E → Fin 4}
    (hκ : O.Coloring κ) (c : Fin 4) : Adm (O.nodeVec r0 k κ) c.val (O.RingLink κ c r0) := by
  have rd_mod := rd_mod' hper
  have gv : ∀ i, i < k → Dred.get (O.nodeVec r0 k κ) i = (κ (O.rd r0 i)).val :=
    fun i hi => get_nodeVec _ hi
  have hlv : (O.nodeVec r0 k κ).length = k := nodeVec_length _
  refine ⟨ringLink_equiv _ _ _ _, ?_, ?_, ?_, ?_⟩
  · intro i hi h
    rw [hlv] at hi
    apply ringLink_edge O hκ c r0 i
    apply Fin.ext
    rw [fin4_xor_val, ← gv _ hi, ← gv _ (by omega)]; exact h
  · intro hk0 h
    rw [hlv] at h ⊢
    have := ringLink_edge O hκ c r0 (k - 1) (by
      apply Fin.ext
      rw [fin4_xor_val, show k - 1 + 1 = k by omega, rd_mod k, Nat.mod_self,
        ← gv 0 hk, ← gv _ (by omega)]
      exact h)
    rw [show k - 1 + 1 = k by omega] at this
    unfold RingLink at this ⊢
    rwa [rd_mod k, Nat.mod_self] at this
  · intro i j hi hj h
    rw [hlv] at hi hj
    rw [gv i hi, gv j hj, ← fin4_xor_val]
    rcases ringLink_class O hκ c r0 h with h' | h'
    · left; rw [h']; rfl
    · right; rw [h']
  · intro i j l m h1 h2 h3 hm hil hjm
    rw [hlv] at hm
    exact ringLink_noncross O hPO hpO κ c r0 h1 h2 h3 (by rw [hper]; exact hm) hil hjm

/-- Flipping a union of blocks is a switch of the coloring. -/
theorem nodeVec_switch (hk : 0 < k) (hper : minimalPeriod O.n r0 = k) (κ : E → Fin 4) (c : Fin 4) {S : ℕ → Bool}
    (hS : ∀ i j, i < k → j < k → O.RingLink κ c r0 i j → S i = S j) :
    O.nodeVec r0 k (O.ringSwitch κ c r0 fun i => S (i % k) = true) = flipL (O.nodeVec r0 k κ) c.val S := by
  have rd_mod := rd_mod' hper
  have hS' : ∀ i j, O.RingLink κ c r0 i j → (S (i % k) = true ↔ S (j % k) = true) := by
    intro i j h
    have : O.RingLink κ c r0 (i % k) (j % k) := by
      unfold RingLink at h ⊢; rwa [← rd_mod, ← rd_mod]
    rw [hS _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) this]
  unfold flipL
  rw [nodeVec_length]
  apply List.map_congr_left
  intro i hi
  have hi := List.mem_range.1 hi
  rw [ringSwitch_rd O κ c r0 hS' i, get_nodeVec _ hi, Nat.mod_eq_of_lt hi]
  split_ifs <;> simp [fin4_xor_val]

theorem nodeSet_kclosed (hPO : O.Planar) (hpO : O.Plain) (hk : 0 < k)
    (hper : minimalPeriod O.n r0 = k) : KClosed (O.nodeSet r0 k) := by
  rintro v ⟨κ, hκ, rfl⟩ c hc1 hc3
  refine ⟨_, nodeVec_adm hPO hpO hk hper hκ ⟨c, by omega⟩, fun S hS => ?_⟩
  rw [nodeVec_length] at hS
  exact ⟨_, O.ringSwitch_coloring hpO hκ _ r0 _, (nodeVec_switch hk hper κ _ hS).symm⟩

theorem nodeSet_perm : FCT.Bulk.PermClosed (O.nodeSet r0 k) := by
  rintro v ⟨κ, hκ, rfl⟩ σ hσ hinj
  let κ' : E → Fin 4 := fun z => ⟨σ (κ z).val, hσ _ (κ z).isLt⟩
  refine ⟨κ', fun x => ⟨?_, ?_⟩, ?_⟩
  · simp only [κ', (hκ x).1]
  · intro e
    apply (hκ x).2
    apply Fin.ext
    exact hinj _ (κ _).isLt _ (κ _).isLt (congrArg Fin.val e)
  · simp [nodeVec, κ']

theorem nodeSet_proper (hk : 0 < k) (hper : minimalPeriod O.n r0 = k) :
    ∀ v, O.nodeSet r0 k v → v.length = k ∧ (∀ d ∈ v, d < 4) ∧ properV k v = true := by
  have rd_mod := rd_mod' hper
  rintro v ⟨κ, hκ, rfl⟩
  refine ⟨nodeVec_length _, ?_, ?_⟩
  · intro d hd
    simp only [nodeVec, List.mem_map] at hd
    obtain ⟨i, -, rfl⟩ := hd
    exact (κ _).isLt
  · by_contra h
    simp only [Bool.not_eq_true] at h
    simp only [properV, List.all_eq_false, List.mem_range, bne_iff_ne, ne_eq,
      not_not] at h
    obtain ⟨i, hi, he⟩ := h
    have hi' : (i + k - 1) % k < k := Nat.mod_lt _ hk
    rw [get_nodeVec _ hi, get_nodeVec _ hi'] at he
    have hprev : O.rd r0 ((i + k - 1) % k) = O.n.symm (O.rd r0 i) := by
      apply O.n.injective
      rw [Equiv.apply_symm_apply, show O.n (O.rd r0 ((i + k - 1) % k)) =
        O.rd r0 ((i + k - 1) % k + 1) from (iterate_succ_apply' _ _ _).symm,
        rd_mod ((i + k - 1) % k + 1), rd_mod i]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + k - 1 + 1 = i + k by omega,
        Nat.add_mod_right]
    rw [hprev, ← f_e_eq, (hκ _).1] at he
    exact (hκ _).2 (Fin.ext he.symm)

open Finset in
theorem nodeSet_counted (hPO : O.Planar) (hpO : O.Plain) (hk : 0 < k) (hper : minimalPeriod O.n r0 = k) : Counted k (O.nodeSet r0 k) := by
  classical
  have := Fintype.ofFinite E
  let K : Finset (E → Fin 4) := univ.filter O.Coloring
  have mK : ∀ κ, κ ∈ K ↔ O.Coloring κ := fun κ => by simp [K]
  refine ⟨K.val.map (O.nodeVec r0 k), fun v => ?_, fun σ hσ hinj => ?_, fun y hy => ?_⟩
  · simp only [Multiset.mem_map, Finset.mem_val, mK, nodeSet, eq_comm]
  · let σ' : Fin 4 → Fin 4 := fun x => ⟨σ x.val, hσ _ x.isLt⟩
    have hσ' : Injective σ' := fun a b h => Fin.ext (hinj _ a.isLt _ b.isLt (congrArg Fin.val h))
    let f : (E → Fin 4) ↪ (E → Fin 4) := ⟨fun κ => σ' ∘ κ, hσ'.comp_left⟩
    have hf : K.map f = K := by
      apply Finset.eq_of_subset_of_card_le _ (by rw [card_map])
      intro κ' h
      obtain ⟨κ, hκ, rfl⟩ := Finset.mem_map.1 h
      exact (mK _).2 fun x => ⟨congrArg σ' (((mK κ).1 hκ) x).1, fun e => (((mK κ).1 hκ) x).2 (hσ' e)⟩
    have : List.map σ ∘ O.nodeVec r0 k = O.nodeVec r0 k ∘ f := by
      funext κ; simp [nodeVec, f, σ']
    conv_rhs => rw [← hf]
    rw [Finset.map_val, Multiset.map_map, Multiset.map_map, this]
  · rw [Multiset.map_map]
    let P (S : Fin k → Bool) : ℕ → Prop := fun i => ext S (i % k) = true
    have hP : ∀ κ, ∀ S ∈ unions k (O.RingLink κ 1 r0), ∀ i j, i < k → j < k → O.RingLink κ 1 r0 i j → ext S i = ext S j := by
      intro κ S hS i j hi hj h
      rw [ext_lt S hi, ext_lt S hj]; exact mem_unions.1 hS _ _ h
    refine average (I := fun κ => unions k (O.RingLink κ 1 r0)) (act := fun κ S => O.ringSwitch κ 1 r0 (P S)) (y := y ∘ O.nodeVec r0 k)
      (fun κ h S _ => (mK _).2 (O.ringSwitch_coloring hpO ((mK κ).1 h) 1 r0 _)) (fun κ h S _ => ?_)
      (fun κ h S _ => O.ringSwitch_twice ((mK κ).1 h) 1 r0 _) (fun κ _ => ⟨fun _ => false, mem_unions.2 fun _ _ _ => rfl⟩) fun κ h => ?_
    · have := O.ringSwitch_cdart ((mK κ).1 h) 1 r0 (P S)
      unfold RingLink; rw [this]
    · have h := (mK κ).1 h
      have := hy _ ⟨κ, h, rfl⟩ _ (nodeVec_adm hPO hpO hk hper h 1) fun S hS => by
        rw [nodeVec_length] at hS
        exact ⟨_, O.ringSwitch_coloring hpO h 1 r0 _, (nodeVec_switch hk hper κ 1 hS).symm⟩
      rw [switchSum] at this
      refine this.trans_eq (sum_congr rfl fun S hS => ?_)
      exact congrArg y (nodeVec_switch hk hper κ 1 (hP κ S hS)).symm

/-- **All there is to know about the color vectors round a node** -/
theorem nodeSet_ring (hPO : O.Planar) (hpO : O.Plain) (hk : 0 < k) (hper : minimalPeriod O.n r0 = k) : RingSet k (O.nodeSet r0 k) :=
  ⟨nodeSet_kclosed hPO hpO hk hper, nodeSet_perm, nodeSet_proper hk hper, nodeSet_counted hPO hpO hk hper⟩

end Map

end FCT

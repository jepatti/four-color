import FCT.Reduce

/-!
# Color vectors round one node

For a planar plain map `O` and a node through `r0` of size `k`, the set of color vectors
`(κ (n^i r0))_{i<k}` of colorings `κ` is Kempe closed, closed under color permutations, and
consists of proper ring vectors. (Factored out of `reduce_of`.)
Ours; nothing here comes from the Lean port.
-/

namespace FCT

open Equiv Function FCT.Dred

universe u

namespace Map

variable {E : Type u} [DecidableEq E] [Finite E] (O : Map E) (r0 : E) (k : ℕ)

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

theorem nodeSet_kclosed (hPO : O.Planar) (hpO : O.Plain) (hk : 0 < k)
    (hper : minimalPeriod O.n r0 = k) : KClosed (O.nodeSet r0 k) := by
  have rd_mod := rd_mod' hper
  rintro v ⟨κ, hκ, rfl⟩ c hc1 hc3
  have hc4 : c < 4 := by omega
  set cF : Fin 4 := ⟨c, hc4⟩
  have gv : ∀ i, i < k → Dred.get (O.nodeVec r0 k κ) i = (κ (O.rd r0 i)).val :=
    fun i hi => get_nodeVec _ hi
  have hlv : (O.nodeVec r0 k κ).length = k := nodeVec_length _
  refine ⟨O.RingLink κ cF r0, ⟨ringLink_equiv _ _ _ _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i hi h
    rw [hlv] at hi
    apply ringLink_edge O hκ cF r0 i
    apply Fin.ext
    rw [fin4_xor_val, ← gv _ hi, ← gv _ (by omega)]; exact h
  · intro hk0 h
    rw [hlv] at h ⊢
    have := ringLink_edge O hκ cF r0 (k - 1) (by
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
    rcases ringLink_class O hκ cF r0 h with h' | h'
    · left; rw [h']; rfl
    · right; rw [h']
  · intro i j l m h1 h2 h3 hm hil hjm
    rw [hlv] at hm
    exact ringLink_noncross O hPO hpO κ cF r0 h1 h2 h3 (by rw [hper]; exact hm) hil hjm
  · intro Sb hS
    rw [hlv] at hS
    let S' : ℕ → Bool := fun i => Sb (i % k)
    have hS' : ∀ i j, O.RingLink κ cF r0 i j → (S' i = true ↔ S' j = true) := by
      intro i j h
      have : O.RingLink κ cF r0 (i % k) (j % k) := by
        unfold RingLink at h ⊢; rwa [← rd_mod, ← rd_mod]
      show Sb (i % k) = true ↔ Sb (j % k) = true
      rw [hS _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) this]
    obtain ⟨κ', hκ', hval⟩ := ringLink_switch O hpO hκ cF r0 (fun i => S' i = true) hS'
    refine ⟨κ', hκ', ?_⟩
    apply List.ext_getElem
    · simp [flipL, nodeVec]
    · intro i h1 h2
      have hi : i < k := by simpa [nodeVec] using h2
      have e1 : (flipL (O.nodeVec r0 k κ) c Sb)[i] = Dred.get (flipL (O.nodeVec r0 k κ) c Sb) i := by
        simp [Dred.get, List.getD_eq_getElem?_getD, h1]
      have e2 : (O.nodeVec r0 k κ')[i] = Dred.get (O.nodeVec r0 k κ') i := by
        simp [Dred.get, List.getD_eq_getElem?_getD, h2]
      rw [e1, e2, get_flipL (by rw [hlv]; exact hi), gv i hi, get_nodeVec _ hi, hval i]
      simp only [S', Nat.mod_eq_of_lt hi]
      split_ifs <;> simp [fin4_xor_val, cF]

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
      Bool.not_eq_true, decide_eq_false_iff_not, not_not] at h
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

end Map

end FCT

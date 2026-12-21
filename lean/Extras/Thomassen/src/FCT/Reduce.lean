import FCT.Glue
import FCT.KempeRing
import FCT.DredX
import FCT.Faces

/-!
# From a D-reducible configuration to a coloring

`reduce`: let `G` be planar, plain and bridgeless, every smaller such map four-colorable, and
let a configuration `C` (kernel data, `C.valid`) occur in `G` (`Occ`: its darts map injectively
into `G`, nodes onto nodes, inner edges onto edges, cut edges leave the image). If `C` is
D-reducible (`DRed C`, a kernel-checked certificate on ring vectors), then `G` is four-colorable.

Proof: shrink the kernel to one node (`shrink`, smaller, still planar/plain/bridgeless), color
the result by minimality, read its ring vectors; they form a Kempe-closed set (`KempeRing`), so
one of them is good, i.e. extends over the kernel faces; glue (`glue`).

Ours; nothing here comes from the Lean port.
-/

set_option linter.unusedSectionVars false

namespace FCT

open Equiv Function FCT.Dred

universe u

namespace Dred.Conf

/-- The facts that `valid` checks, as propositions. -/
structure Spec (C : Conf) : Prop where
  nC_lt : ∀ y < C.m, C.nC y < C.m
  ni_lt : ∀ y < C.m, C.ni y < C.m
  n_ni : ∀ y < C.m, C.nC (C.ni y) = y
  eC_lt : ∀ y < C.m, C.eC y < C.m
  ee : ∀ y < C.m, C.eC (C.eC y) = y
  face_f : ∀ y < C.m, C.inner y = true → C.face (C.fC y) = C.face y
  face_lt : ∀ y < C.m, C.face y < C.nF
  cut_ring : ∀ y < C.m, C.inner y = false → ∃ i < C.k, C.ring i = y
  k_le : C.k ≤ C.nF
  k_pos : 0 < C.k
  ring_lt : ∀ i < C.k, C.ring i < C.m
  ring_cut : ∀ i < C.k, C.inner (C.ring i) = false
  ring_face : ∀ i < C.k, C.face (C.ring i) = i
  ring_walk : ∀ i < C.k, C.walk C.m (C.ni (C.ring ((i + 1) % C.k))) = C.ring i
  ring_inj : ∀ i < C.k, ∀ j < C.k, C.ring i = C.ring j → i = j
  ex_inner : ∃ y < C.m, C.inner y = true

theorem spec_of_valid (C : Conf) (h : C.valid = true) : C.Spec := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hA, hk1⟩, hk2⟩, hR⟩, hI⟩, hE⟩ := h
  refine ⟨fun y hy => (hA y hy).1.1.1.1.1.1.1.1, fun y hy => (hA y hy).1.1.1.1.1.1.1.2,
    fun y hy => (hA y hy).1.1.1.1.1.1.2, fun y hy => (hA y hy).1.1.1.1.2,
    fun y hy => (hA y hy).1.1.1.2, fun y hy h => ?_, fun y hy => (hA y hy).1.2,
    fun y hy h => ?_, hk1, hk2, fun i hi => (hR i hi).1.1.1, fun i hi => (hR i hi).1.1.2,
    fun i hi => (hR i hi).1.2, fun i hi => (hR i hi).2, fun i hi j hj e => ?_, hE⟩
  · rcases (hA y hy).1.1.2 with h' | h'
    · rw [h] at h'; exact absurd h' (by simp)
    · exact h'
  · rcases (hA y hy).2 with h' | h'
    · rw [h] at h'; exact absurd h' (by simp)
    · exact h'
  · rcases hI i hi j hj with h' | h'
    · exact absurd e h'
    · exact h'

/-- Some dart lies on a kernel face (a face that is not a ring face). -/
def hasInner (C : Conf) : Bool := (List.range C.m).any (fun y => decide (C.k ≤ C.face y))

end Dred.Conf

namespace Map

variable {D : Type u} [DecidableEq D] [Finite D]

/-- Every planar plain bridgeless map with fewer faces than `G` is four-colorable. -/
def MinBelow (G : Map D) : Prop :=
  ∀ (D' : Type u) [DecidableEq D'] [Finite D'] (M : Map D'), M.Planar → M.Plain →
    M.Bridgeless → orbits M.f < orbits G.f → M.FourColorable

/-- An occurrence of the configuration `C` in the map `G`. -/
structure Occ (C : Conf) (G : Map D) where
  φ : ℕ → D
  inj : ∀ y < C.m, ∀ y' < C.m, φ y = φ y' → y = y'
  hn : ∀ y < C.m, G.n (φ y) = φ (C.nC y)
  he : ∀ y < C.m, C.inner y = true → G.e (φ y) = φ (C.eC y)

theorem enc_lt : ∀ v : List ℕ, (∀ d ∈ v, d < 4) → enc v < 4 ^ v.length
  | [], _ => by simp [enc]
  | d :: l, h => by
    have hd : d < 4 := h d (by simp)
    have := enc_lt l (fun x hx => h x (by simp [hx]))
    simp only [enc, List.length_cons, pow_succ]
    omega

theorem fin4_xor_val (a b : Fin 4) : (a ^^^ b).val = a.val ^^^ b.val := by
  revert a b; decide

theorem get_vec {k : ℕ} (g : ℕ → Fin 4) {i : ℕ} (hi : i < k) :
    Dred.get ((List.range k).map (fun i => (g i).val)) i = (g i).val := get_map_range _ hi

/-- All darts of an occurrence (the darts at kernel nodes). -/
def Occ.Kall {C : Conf} {G : Map D} (o : Occ C G) : D → Prop := fun z => ∃ y, y < C.m ∧ o.φ y = z

/-- The inner darts of an occurrence: images of inner darts of `C`. The remainder is
`G.shrink (G.Outer o.K)`; an edge of `G` joining two kernel nodes that is not an edge of `C`
stays in the remainder. -/
def Occ.K {C : Conf} {G : Map D} (o : Occ C G) : D → Prop :=
  fun z => ∃ y, y < C.m ∧ C.inner y = true ∧ o.φ y = z

/-- **Gluing, general form.** `I` is the set of darts colored by `κK`; `K` contains the face
successors of `I`, and `κK` agrees with the remainder coloring on `K` outside `I`. -/
theorem glue_gen (M : Map D) (hp : M.Plain) {K I : D → Prop}
    (hIf : ∀ z, M.Inner I z → K (M.f z))
    {κO : {z // M.Outer I z} → Fin 4} (hO : (M.shrink (M.Outer I)).Coloring κO)
    (κK : D → Fin 4)
    (hE : ∀ z, M.Inner I z → κK (M.e z) ≠ κK z)
    (hF : ∀ z, M.Inner I z → κK (M.f z) = κK z)
    (hA' : ∀ s, K s → ¬ M.Inner I s → liftCol κO s = κK s) :
    M.FourColorable := by
  classical
  have hPc := M.outer_eclosed hp I
  set κ : D → Fin 4 := fun z => if M.Inner I z then κK z else liftCol κO z with hκdef
  have kin : ∀ z, M.Inner I z → κ z = κK z := fun z h => if_pos h
  have kout : ∀ z, ¬ M.Inner I z → κ z = liftCol κO z := fun z h => if_neg h
  refine ⟨κ, fun z => ⟨?_, ?_⟩⟩
  · by_cases hz : M.Inner I z
    · have hfK := hIf z hz
      by_cases hfz : M.Inner I (M.f z)
      · rw [kin _ hfz, kin _ hz, hF z hz]
      · rw [kout _ hfz, kin _ hz, hA' _ hfK hfz, hF z hz]
    · by_cases hfz : M.Inner I (M.f z)
      · obtain ⟨j, hj, hjz, hkeep, hI⟩ := isFR_frPerm M.f (M.Outer I) (x := z) hz
        have hc := (M.coloring_shrink hp hPc hO hz).1
        rw [hjz] at hkeep
        rw [kin _ hfz, kout _ hz, ← hc, hjz]
        have walk : ∀ i, 1 ≤ i → i < j → M.Inner I ((⇑M.f)^[i] z) ∧
            κK ((⇑M.f)^[i] z) = κK (M.f z) := by
          intro i h1 h2
          induction i with
          | zero => omega
          | succ i ih =>
            refine ⟨not_not.1 (hI (i + 1) (by omega) h2), ?_⟩
            rcases Nat.eq_zero_or_pos i with rfl | hi
            · rfl
            · obtain ⟨hin, hk⟩ := ih hi (by omega)
              rw [iterate_succ_apply', hF _ hin, hk]
        have hj2 : 2 ≤ j := by
          by_contra h
          have : j = 1 := by omega
          subst this; exact hkeep hfz
        obtain ⟨hin, hk⟩ := walk (j - 1) (by omega) (by omega)
        have e1 : (⇑M.f)^[j] z = M.f ((⇑M.f)^[j - 1] z) := by
          rw [← iterate_succ_apply' (f := M.f), show (j - 1).succ = j by omega]
        rw [e1, hA' _ (hIf _ hin) (by rw [← e1]; exact hkeep), hF _ hin, hk]
      · rw [kout _ hfz, kout _ hz]
        have := (M.coloring_shrink hp hPc hO hz).1
        rwa [frPerm_eq_of_mem M.f _ hz hfz] at this
  · by_cases hz : M.Inner I z
    · have hez : M.Inner I (M.e z) := ⟨hz.2, by rw [(hp z).1]; exact hz.1⟩
      rw [kin _ hz, kin _ hez]; exact hE z hz
    · have hez : ¬ M.Inner I (M.e z) := fun h =>
        hz ⟨by have := h.2; rwa [(hp z).1] at this, h.1⟩
      rw [kout _ hz, kout _ hez]
      exact (M.coloring_shrink hp hPc hO hz).2

/-- The ring vector of a coloring of the remainder (read at the cut darts). -/
noncomputable def Occ.vecL {C : Conf} {G : Map D} (o : Occ C G)
    (κ : {z // G.Outer o.K z} → Fin 4) : List ℕ :=
  (List.range C.k).map (fun i => (liftCol κ (o.φ (C.ring i))).val)

/-- **Reduction theorem, general form.** If some ring vector of every Kempe-closed,
permutation-closed set that contains all ring vectors of colorings of the remainder is good,
then `G` is four-colorable. -/
theorem reduce_of (G : Map D) (C : Conf) (hv : C.valid = true) (hP : G.Planar)
    (hp : G.Plain) (o : Occ C G)
    (hgood : ∀ Λ : List ℕ → Prop, KClosed Λ → FCT.Bulk.PermClosed Λ →
      (∀ v, Λ v → v.length = C.k ∧ (∀ d ∈ v, d < 4) ∧ properV C.k v = true) →
      (∀ κ, (G.shrink (G.Outer o.K)).Coloring κ → Λ (o.vecL κ)) → ∃ v, Λ v ∧ C.Good v) :
    G.FourColorable := by
  classical
  have S := C.spec_of_valid hv
  set φ := o.φ
  set K : D → Prop := fun z => ∃ y, y < C.m ∧ φ y = z with hKdef
  -- the kernel is a union of nodes
  have phi_ni : ∀ y < C.m, G.n.symm (φ y) = φ (C.ni y) := by
    intro y hy
    apply G.n.injective; simp only [Equiv.apply_symm_apply]
    rw [o.hn _ (S.ni_lt y hy), S.n_ni y hy]
  have hK : G.NClosed K := by
    intro z
    constructor
    · rintro ⟨y, hy, hyz⟩
      refine ⟨C.ni y, S.ni_lt y hy, ?_⟩
      rw [← phi_ni y hy, hyz]; simp
    · rintro ⟨y, hy, rfl⟩
      exact ⟨C.nC y, S.nC_lt y hy, (o.hn y hy).symm⟩
  set I := o.K with hIdef
  have inner_e : ∀ y < C.m, C.inner y = true → C.inner (C.eC y) = true := by
    intro y hy h
    simp only [Conf.inner, bne_iff_ne, ne_eq] at h ⊢
    rw [S.ee y hy]; exact fun e => h e.symm
  have inner_iff : ∀ y < C.m, G.Inner I (φ y) ↔ C.inner y = true := by
    intro y hy
    constructor
    · rintro ⟨⟨y', hy', hin', e⟩, -⟩
      rwa [o.inj _ hy' _ hy e] at hin'
    · intro h
      exact ⟨⟨y, hy, h, rfl⟩, ⟨C.eC y, S.eC_lt y hy, inner_e y hy h, (o.he y hy h).symm⟩⟩
  have inner_of : ∀ z, G.Inner I z → ∃ y < C.m, C.inner y = true ∧ φ y = z := by
    rintro z ⟨⟨y, hy, hin, rfl⟩, -⟩; exact ⟨y, hy, hin, rfl⟩
  have f_phi : ∀ y < C.m, C.inner y = true → G.f (φ y) = φ (C.fC y) := by
    intro y hy h
    rw [G.f_eq_n_inv_e hp, o.he y hy h, phi_ni _ (S.eC_lt y hy)]; rfl
  have fC_lt : ∀ y < C.m, C.fC y < C.m := fun y hy => S.ni_lt _ (S.eC_lt y hy)
  -- the remainder
  set P := G.Outer I with hPdef
  have hPe := G.outer_eclosed hp I
  set O := G.shrink P
  -- the ring
  set k := C.k
  have hk := S.k_pos
  have ringP : ∀ i < k, P (φ (C.ring i)) := fun i hi h =>
    absurd ((inner_iff _ (S.ring_lt i hi)).1 h) (by rw [S.ring_cut i hi]; simp)
  let r : ℕ → {z // P z} := fun i =>
    ⟨φ (C.ring (i % k)), ringP _ (Nat.mod_lt _ hk)⟩
  have ringStep : ∀ i, O.n (r i) = r (i + 1) := by
    intro i
    set t := (i + 1) % k
    have ht : t < k := Nat.mod_lt _ hk
    have hi : i % k < k := Nat.mod_lt _ hk
    have htt : (i % k + 1) % k = t := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    set x := φ (C.ring t)
    have hxP : P x := ringP t ht
    have hwalk := S.ring_walk (i % k) hi
    rw [htt] at hwalk
    have hcut := S.ring_cut (i % k) hi
    rw [← hwalk] at hcut
    obtain ⟨j, hj, hI⟩ := C.walk_spec _ _ hcut
    rw [hwalk] at hj
    set w := C.ni (C.ring t)
    have hw : w < C.m := S.ni_lt _ (S.ring_lt t ht)
    have iter_lt : ∀ i' ≤ j, C.fC^[i'] w < C.m := by
      intro i' _
      induction i' with
      | zero => exact hw
      | succ i' ih => rw [iterate_succ_apply']; exact fC_lt _ (ih (by omega))
    have fwalk : ∀ i' ≤ j, (⇑G.f)^[i' + 1] (G.e x) = φ (C.fC^[i'] w) := by
      intro i' hi'
      induction i' with
      | zero =>
        show G.f (G.e x) = φ w
        rw [f_e_eq, phi_ni _ (S.ring_lt t ht)]
      | succ i' ih =>
        rw [iterate_succ_apply', ih (by omega), f_phi _ (iter_lt i' (by omega))
          (hI i' (by omega)), ← iterate_succ_apply' C.fC]
    have hfr : frPerm G.f P (G.e x) = φ (C.ring (i % k)) := by
      have heP : P (G.e x) := (hPe x).2 hxP
      apply frPerm_eq G.f P heP
      refine ⟨j + 1, by omega, by rw [fwalk j le_rfl, hj], ringP _ hi, fun i' h1 h2 => ?_⟩
      obtain ⟨i'', rfl⟩ : ∃ i'', i' = i'' + 1 := ⟨i' - 1, by omega⟩
      rw [fwalk i'' (by omega)]
      intro h
      exact h ((inner_iff _ (iter_lt i'' (by omega))).2 (hI i'' (by omega)))
    have e1 : O.e (r (i + 1)) = ⟨G.e x, (hPe x).2 hxP⟩ := Subtype.ext (G.shrink_e hp hPe _)
    have e2 : O.f ⟨G.e x, (hPe x).2 hxP⟩ = r i := Subtype.ext (by
      rw [G.shrink_f]; exact hfr)
    have := O.nfe (r (i + 1))
    rw [e1, e2] at this
    exact this
  have rd_eq : ∀ i, O.rd (r 0) i = r i := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [show O.rd (r 0) (i + 1) = O.n (O.rd (r 0) i) from iterate_succ_apply' _ _ _, ih,
        ringStep]
  have r_inj : ∀ i < k, ∀ j < k, r i = r j → i = j := by
    intro i hi j hj e
    have e' := congrArg Subtype.val e
    simp only [r, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at e'
    exact S.ring_inj i hi j hj (o.inj _ (S.ring_lt i hi) _ (S.ring_lt j hj) e')
  have hper : minimalPeriod O.n (r 0) = k := by
    have hpt : IsPeriodicPt O.n k (r 0) := by
      show (⇑O.n)^[k] (r 0) = r 0
      rw [show (⇑O.n)^[k] (r 0) = O.rd (r 0) k from rfl, rd_eq]
      simp [r, Nat.mod_self]
    have h1 := hpt.minimalPeriod_le hk
    have h2 := minimalPeriod_pos_of_mem_periodicPts ⟨k, hk, hpt⟩
    have h3 := iterate_minimalPeriod (f := O.n) (x := r 0)
    rw [show (⇑O.n)^[minimalPeriod O.n (r 0)] (r 0) = O.rd (r 0) (minimalPeriod O.n (r 0))
      from rfl, rd_eq] at h3
    by_contra hne
    have := r_inj _ (by omega) 0 hk h3
    omega
  -- ring vectors of colorings of the remainder
  let vec : ({z // P z} → Fin 4) → List ℕ := fun κ =>
    (List.range k).map (fun i => (κ (O.rd (r 0) i)).val)
  let Λ : List ℕ → Prop := fun v => ∃ κ, O.Coloring κ ∧ v = vec κ
  have hlen : ∀ v, Λ v → v.length = C.k ∧ ∀ d ∈ v, d < 4 := by
    rintro v ⟨κ, -, rfl⟩
    refine ⟨by simp [vec, k], ?_⟩
    intro d hd
    simp only [vec, List.mem_map] at hd
    obtain ⟨i, -, rfl⟩ := hd
    exact (κ _).isLt
  have rd_mod : ∀ i, O.rd (r 0) i = O.rd (r 0) (i % k) := by
    intro i; rw [rd_eq, rd_eq]; simp [r, Nat.mod_mod]
  have hKC : KClosed Λ := by
    rintro v ⟨κ, hκ, rfl⟩ c hc1 hc3
    have hc4 : c < 4 := by omega
    set cF : Fin 4 := ⟨c, hc4⟩
    have hpO := G.plain_shrink hp hPe
    have hPO := G.planar_shrink hp hPe hP
    have gv : ∀ i, i < k → Dred.get (vec κ) i = (κ (O.rd (r 0) i)).val := fun i hi => get_vec _ hi
    have hlv : (vec κ).length = k := by simp [vec]
    refine ⟨O.RingLink κ cF (r 0), ⟨ringLink_equiv _ _ _ _, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro i hi h
      rw [hlv] at hi
      apply ringLink_edge O hκ cF (r 0) i
      apply Fin.ext
      rw [fin4_xor_val, ← gv _ hi, ← gv _ (by omega)]; exact h
    · intro hk0 h
      rw [hlv] at h ⊢
      have := ringLink_edge O hκ cF (r 0) (k - 1) (by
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
      rcases ringLink_class O hκ cF (r 0) h with h' | h'
      · left; rw [h']; rfl
      · right; rw [h']
    · intro i j l m h1 h2 h3 hm hil hjm
      rw [hlv] at hm
      exact ringLink_noncross O hPO hpO κ cF (r 0) h1 h2 h3 (by rw [hper]; exact hm) hil hjm
    · intro Sb hS
      rw [hlv] at hS
      let S' : ℕ → Bool := fun i => Sb (i % k)
      have hS' : ∀ i j, O.RingLink κ cF (r 0) i j → (S' i = true ↔ S' j = true) := by
        intro i j h
        have : O.RingLink κ cF (r 0) (i % k) (j % k) := by
          unfold RingLink at h ⊢; rwa [← rd_mod, ← rd_mod]
        show Sb (i % k) = true ↔ Sb (j % k) = true
        rw [hS _ _ (Nat.mod_lt _ hk) (Nat.mod_lt _ hk) this]
      obtain ⟨κ', hκ', hval⟩ := ringLink_switch O hpO hκ cF (r 0) (fun i => S' i = true) hS'
      refine ⟨κ', hκ', ?_⟩
      apply List.ext_getElem
      · simp [flipL, vec]
      · intro i h1 h2
        have hi : i < k := by simpa [vec] using h2
        have e1 : (flipL (vec κ) c Sb)[i] = Dred.get (flipL (vec κ) c Sb) i := by
          simp [Dred.get, List.getD_eq_getElem?_getD, h1]
        have e2 : (vec κ')[i] = Dred.get (vec κ') i := by
          simp [Dred.get, List.getD_eq_getElem?_getD, h2]
        rw [e1, e2, get_flipL (by rw [hlv]; exact hi), gv i hi, get_vec _ hi, hval i]
        simp only [S', Nat.mod_eq_of_lt hi]
        split_ifs <;> simp [fin4_xor_val, cF]
  -- ring vectors are proper
  have hprop : ∀ κ, O.Coloring κ → properV C.k (vec κ) = true := by
    intro κ hκ
    by_contra h
    simp only [Bool.not_eq_true] at h
    simp only [properV, List.all_eq_false, List.mem_range, bne_iff_ne, ne_eq,
      Bool.not_eq_true, decide_eq_false_iff_not, not_not] at h
    obtain ⟨i, hi, he⟩ := h
    have hi' : (i + k - 1) % k < k := Nat.mod_lt _ hk
    rw [get_vec _ hi, get_vec _ hi'] at he
    have hprev : O.rd (r 0) ((i + k - 1) % k) = O.n.symm (O.rd (r 0) i) := by
      apply O.n.injective
      rw [Equiv.apply_symm_apply, show O.n (O.rd (r 0) ((i + k - 1) % k)) =
        O.rd (r 0) ((i + k - 1) % k + 1) from (iterate_succ_apply' _ _ _).symm,
        rd_mod ((i + k - 1) % k + 1), rd_mod i]
      congr 1
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + k - 1 + 1 = i + k by omega,
        Nat.add_mod_right]
    rw [hprev, ← f_e_eq, (hκ _).1] at he
    exact (hκ _).2 (Fin.ext he.symm)
  -- closed under color permutations
  have hPC : FCT.Bulk.PermClosed Λ := by
    rintro v ⟨κ, hκ, rfl⟩ σ hσ hinj
    let κ' : {z // P z} → Fin 4 := fun z => ⟨σ (κ z).val, hσ _ (κ z).isLt⟩
    refine ⟨κ', fun x => ⟨?_, ?_⟩, ?_⟩
    · simp only [κ', (hκ x).1]
    · intro e
      apply (hκ x).2
      apply Fin.ext
      exact hinj _ (κ _).isLt _ (κ _).isLt (congrArg Fin.val e)
    · simp [vec, κ']
  -- some ring vector is good
  have vec_eq : ∀ κ, vec κ = o.vecL κ := by
    intro κ
    apply List.ext_getElem
    · simp [vec, Occ.vecL, k]
    · intro i h1 h2
      have hi : i < k := by simpa [vec] using h1
      simp only [vec, Occ.vecL, List.getElem_map, List.getElem_range]
      rw [rd_eq]
      have hr : r i = ⟨φ (C.ring i), ringP i hi⟩ := Subtype.ext (by simp [r, Nat.mod_eq_of_lt hi])
      rw [hr]
      unfold liftCol
      split_ifs with h
      · rfl
      · exact absurd (ringP i hi) h
  have hgood : ∃ κ, O.Coloring κ ∧ C.Good (vec κ) := by
    obtain ⟨v, ⟨κ, hκ, rfl⟩, hgv⟩ := hgood Λ hKC hPC
      (fun v hv => by
        obtain ⟨κ, hκ, rfl⟩ := hv
        exact ⟨(hlen _ ⟨κ, hκ, rfl⟩).1, (hlen _ ⟨κ, hκ, rfl⟩).2, hprop κ hκ⟩)
      (fun κ hκ => ⟨κ, hκ, (vec_eq κ).symm⟩)
    exact ⟨κ, hκ, hgv⟩
  obtain ⟨κ, hκ, hgv⟩ := hgood
  have h4 := hlen _ ⟨κ, hκ, rfl⟩
  obtain ⟨col, hcl, hc4, hcv, hPOK⟩ := hgv
  -- the kernel coloring
  let ψ : D → ℕ := fun z => if h : K z then Classical.choose h else 0
  have hψ : ∀ y < C.m, ψ (φ y) = y := by
    intro y hy
    have h : K (φ y) := ⟨y, hy, rfl⟩
    simp only [ψ, dif_pos h]
    have := Classical.choose_spec h
    exact o.inj _ this.1 _ hy this.2
  let κK : D → Fin 4 := fun z => ⟨Dred.get col (C.face (ψ z)) % 4, Nat.mod_lt _ (by omega)⟩
  have col4 : ∀ q, Dred.get col q < 4 := by
    intro q
    simp only [Dred.get, List.getD_eq_getElem?_getD]
    cases h : col[q]? with
    | none => simp
    | some d => exact hc4 d (List.mem_of_getElem? h)
  have κK_phi : ∀ y < C.m, (κK (φ y)).val = Dred.get col (C.face y) := by
    intro y hy; simp only [κK, hψ y hy]; exact Nat.mod_eq_of_lt (col4 _)
  have pair_ne : ∀ y < C.m, C.inner y = true → Dred.get col (C.face y) ≠ Dred.get col (C.face (C.eC y)) := by
    intro y hy hin
    have hmem : (min (C.face y) (C.face (C.eC y)), max (C.face y) (C.face (C.eC y))) ∈ C.pairs := by
      simp only [Conf.pairs, List.mem_map, List.mem_filter, List.mem_range]
      exact ⟨y, ⟨hy, hin⟩, rfl⟩
    have hlt : max (C.face y) (C.face (C.eC y)) < col.length := by
      rw [hcl]; exact max_lt (S.face_lt y hy) (S.face_lt _ (S.eC_lt y hy))
    obtain ⟨-, hne⟩ := hPOK _ hmem hlt
    simp only at hne
    rcases le_total (C.face y) (C.face (C.eC y)) with h | h
    · rwa [min_eq_left h, max_eq_right h] at hne
    · rw [min_eq_right h, max_eq_left h] at hne; exact Ne.symm hne
  refine G.glue_gen hp (K := K) (fun z hz => ?_) hκ κK ?_ ?_ ?_
  · obtain ⟨y, hy, hin, rfl⟩ := inner_of z hz
    rw [f_phi y hy hin]; exact ⟨_, fC_lt y hy, rfl⟩
  · intro z hz
    obtain ⟨y, hy, hin, rfl⟩ := inner_of z hz
    rw [o.he y hy hin]
    intro e
    apply pair_ne y hy hin
    rw [← κK_phi y hy, ← κK_phi _ (S.eC_lt y hy), e]
  · intro z hz
    obtain ⟨y, hy, hin, rfl⟩ := inner_of z hz
    rw [f_phi y hy hin]
    apply Fin.ext
    rw [κK_phi _ (fC_lt y hy), κK_phi y hy, S.face_f y hy hin]
  · rintro s ⟨y, hy, rfl⟩ hes
    have hcut : C.inner y = false := by
      by_contra h
      exact hes ((inner_iff y hy).2 (by simpa using h))
    obtain ⟨i, hi, rfl⟩ := S.cut_ring y hy hcut
    rw [liftCol_of κ (ringP i hi)]
    have hr : (⟨φ (C.ring i), ringP i hi⟩ : {z // P z}) = O.rd (r 0) i := by
      rw [rd_eq]; apply Subtype.ext
      show φ (C.ring i) = φ (C.ring (i % k)); rw [Nat.mod_eq_of_lt (show i < k from hi)]
    rw [hr]
    apply Fin.ext
    rw [κK_phi _ hy, S.ring_face i hi, hcv i (by rw [h4.1]; exact hi), get_vec _ hi]

/-- **Reduction theorem for a D-reducible configuration.** -/
theorem _root_.FCT.Dred.Conf.hasInner_spec {C : Conf} (h : C.hasInner = true) :
    ∃ y < C.m, C.k ≤ C.face y := by
  simpa [Conf.hasInner] using h

/-- The face of `φ y` for a dart `y` on a kernel face consists of inner darts. -/
theorem Occ.inner_face {C : Conf} {G : Map D} (o : Occ C G) (hv : C.valid = true) (hp : G.Plain)
    {y : ℕ} (hy : y < C.m) (hk : C.k ≤ C.face y) :
    ∀ i, G.Inner o.K ((⇑G.f)^[i] (o.φ y)) := by
  have S := C.spec_of_valid hv
  have phi_ni : ∀ y < C.m, G.n.symm (o.φ y) = o.φ (C.ni y) := by
    intro y hy
    apply G.n.injective; simp only [Equiv.apply_symm_apply]
    rw [o.hn _ (S.ni_lt y hy), S.n_ni y hy]
  have inn : ∀ w < C.m, C.k ≤ C.face w → C.inner w = true := by
    intro w hw hkw
    by_contra hc
    obtain ⟨i, hi, hiw⟩ := S.cut_ring w hw (by simpa using hc)
    have := S.ring_face i hi; rw [hiw] at this; omega
  have step : ∀ i, C.fC^[i] y < C.m ∧ C.face (C.fC^[i] y) = C.face y ∧
      (⇑G.f)^[i] (o.φ y) = o.φ (C.fC^[i] y) := by
    intro i
    induction i with
    | zero => exact ⟨hy, rfl, rfl⟩
    | succ i ih =>
      obtain ⟨hl, hf, he⟩ := ih
      have hin := inn _ hl (hf ▸ hk)
      refine ⟨?_, ?_, ?_⟩
      · rw [iterate_succ_apply']; exact S.ni_lt _ (S.eC_lt _ hl)
      · rw [iterate_succ_apply', S.face_f _ hl hin, hf]
      · rw [iterate_succ_apply', iterate_succ_apply', he, G.f_eq_n_inv_e hp, o.he _ hl hin,
          phi_ni _ (S.eC_lt _ hl)]; rfl
  intro i
  obtain ⟨hl, hf, he⟩ := step i
  have hin := inn _ hl (hf ▸ hk)
  rw [he]
  have hin' : C.inner (C.eC (C.fC^[i] y)) = true := by
    simp only [Conf.inner, bne_iff_ne, ne_eq] at hin ⊢
    rw [S.ee _ hl]; exact fun e => hin e.symm
  exact ⟨⟨_, hl, hin, rfl⟩, ⟨C.eC _, S.eC_lt _ hl, hin', (o.he _ hl hin).symm⟩⟩

theorem reduce (G : Map D) (C : Conf) (hv : C.valid = true) (hd : DRedX C) (hP : G.Planar)
    (hp : G.Plain) (hb : G.Bridgeless)
    (hmin : G.MinBelow) (o : Occ C G) (hf : C.hasInner = true := by decide +kernel) :
    G.FourColorable := by
  classical
  have S := C.spec_of_valid hv
  have hPe := G.outer_eclosed hp o.K
  obtain ⟨y1, hy1, hk1⟩ := C.hasInner_spec hf
  have hOcard : orbits (G.shrink (G.Outer o.K)).f < orbits G.f :=
    G.faces_shrink_lt _ (z := o.φ y1) (fun i h => h (o.inner_face hv hp hy1 hk1 i))
  obtain ⟨κO, hκO⟩ := hmin _ _ (G.planar_shrink hp hPe hP) (G.plain_shrink hp hPe)
    (G.bridgeless_shrink hp hPe hb) hOcard
  apply reduce_of G C hv hP hp o
  intro Λ hKC hPC hl hall
  by_contra hno
  push Not at hno
  exact hd Λ hKC hPC hl (fun v hv h => hno v hv h) _ (hall κO hκO)

end Map

end FCT
